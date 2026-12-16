import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumPackets

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Minimum.Build

/-- A further invariant of the same computation. The extra parameter
carries data such as the labels of the completed drawing. -/
structure Family (A : F) where
  holds : {m : Nat} → (N p b out d w j z extra : Term m) → Formula m
  free : ∀ {m : Nat} (N p b out d w j z extra : Term m),
    QuantifierFree (holds N p b out d w j z extra)
  subst : ∀ {m l : Nat} (N p b out d w j z extra : Term m) (σ : Fin m → Term l),
    (holds N p b out d w j z extra).subst σ =
      holds (N.subst σ) (p.subst σ) (b.subst σ) (out.subst σ) (d.subst σ) (w.subst σ)
        (j.subst σ) (z.subst σ) (extra.subst σ)
  grow : ∀ {m : Nat} {Γ : List (Formula m)} {N p b out d w j z extra t : Term m},
    Proof Γ (atPage A N p b out d w j z) →
    Proof Γ (saved A N p out j z) →
    Proof Γ (holds N p b out d w j z extra) →
    Proof Γ (mem (fst out) (pageAt N b j)) →
    Proof Γ (.eq t (update A j z N b d w)) →
    Proof Γ (holds N p b out d w (.unary .succ j) t extra)

namespace Family
variable {A : F} (P : Family A) {extra : Term n}

def joint (a N p b out d w j extra : Term n) :=
  Formula.conj (verified A a N p b out d w j)
    (P.holds N p b out d w j (run A j a N b d w) extra)

theorem substJoint {l : Nat} (a N p b out d w j extra : Term n) (σ : Fin n → Term l) :
    (P.joint a N p b out d w j extra).subst σ =
      P.joint (a.subst σ) (N.subst σ) (p.subst σ) (b.subst σ) (out.subst σ)
        (d.subst σ) (w.subst σ) (j.subst σ) (extra.subst σ) := by
  simp only [joint,Formula.subst,substVerified,P.subst,substRun]

def claim (a N p b out d w k j extra : Term n) :=
  Formula.imp (Internal.lower (.unary .succ k) j) (P.joint a N p b out d w j extra)

theorem freeClaim (a N p b out d w k j extra : Term n) :
    QuantifierFree (P.claim a N p b out d w k j extra) := by
  refine .imp (.eq _ _) (.conj ?_ (P.free _ _ _ _ _ _ _ _ _))
  repeat' first | apply QuantifierFree.conj | exact .eq _ _

def advance (budget : Proof Δ (funds A N s w))
    (ih : Proof Δ (P.claim a N p (mid N s x (lengthTwo k)) (post N s x k) d w k j extra)) :
    Proof Δ (P.claim a N p (mid N s x (lengthTwo k)) (post N s x k) d w k (.unary .succ j) extra) := by
  refine .impIntro ?_
  have lt := branchAssumption (Δ := Δ) (Internal.lower (.unary .succ k) (.unary .succ j))
  have h := Proof.impElim (PRA.under _ ih) (withinPrev lt)
  have prev := Proof.conjLeft h
  exact .conjIntro (advanceVerified A lt (PRA.under _ budget) prev)
    (P.grow (.conjLeft prev) (.conjRight prev) (.conjRight h)
      (Color.slotMem (reserveAt N (mid N s x (lengthTwo k)) (withinShift lt)).page)
      (step A j a _ _ _ _))

def through (budget : Proof Δ (funds A N s w))
    (base : Proof Δ (P.joint a N p (mid N s x (lengthTwo k)) (post N s x k) d w .zero extra))
    (lt : Proof Δ (Internal.lower (.unary .succ k) j)) :
    Proof Δ (P.joint a N p (mid N s x (lengthTwo k)) (post N s x k) d w j extra) := by
  let b := mid N s x (lengthTwo k)
  let out := post N s x k
  let Q := P.claim (rise a) (rise N) (rise p) (rise b) (rise out) (rise d) (rise w)
    (rise k) (.var 0) (rise extra)
  have law : Proof (funds A N s w :: Δ) (.all Q) := by
    refine .induction Q (P.freeClaim _ _ _ _ _ _ _ _ _ _) ?_ ?_
    · simp only [Q,claim,Internal.lower,Formula.instantiate,Formula.subst,substJoint,
        Term.subst_binary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (PRA.under _ (PRA.under _ base))
    · simp only [Q,claim,Internal.lower,atSuccessor,Formula.subst,substJoint,
        Term.subst_binary,Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      have e : rise (lengthTwo k) = lengthTwo (rise k) := by
        simp only [lengthTwo,rise,Term.rename_unary]
      unfold b out
      rw [Cert.riseMid,e,risePost]
      refine .impIntro (P.advance (s := rise s) (x := rise x) (j := .var 0) ?_
        (.logical (.premise .zero)))
      rw [← riseFunds]
      exact .logical (.premise (.succ .zero))
  have h := Proof.allElim j (Proof.impElim (.impIntro law) budget)
  simp only [Q,claim,Internal.lower,Formula.instantiate,Formula.subst,substJoint,
    Term.subst_binary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] at h
  exact .impElim h lt
end Family
end Minimum.Build

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
