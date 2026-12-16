import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumStages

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

def prefixClaim (A : F) (a N p b out d w k j : Term n) :=
  Formula.imp (Internal.lower (.unary .succ k) j) (stage A a N p b out d w j)

theorem freePrefix (A : F) (a N p b out d w k j : Term n) :
    QuantifierFree (prefixClaim A a N p b out d w k j) :=
  .imp (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))

def advance (A : F)
    (budget : Proof Δ (funds A N s w))
    (ih : Proof Δ (prefixClaim A a N p (mid N s x (lengthTwo k)) (post N s x k) d w k j)) :
    Proof Δ (prefixClaim A a N p (mid N s x (lengthTwo k)) (post N s x k) d w k (.unary .succ j)) := by
  refine .impIntro ?_
  have lt := branchAssumption (Δ := Δ) (Internal.lower (.unary .succ k) (.unary .succ j))
  exact nextStage A lt (PRA.under _ budget) (.impElim (PRA.under _ ih) (withinPrev lt))

theorem risePost (N s x k : Term n) :
    rise (post N s x k) = post (rise N) (rise s) (rise x) (rise k) := by
  rw [post,Cert.riseOutput]
  have e : rise (lengthTwo k) = lengthTwo (rise k) := by
    simp only [lengthTwo,rise,Term.rename_unary]
  rw [e]
  rfl

/-- Quantifier-free induction on the number of saved denials. The last
admissible index is k+1, when the board includes the final marker. -/
def through (A : F)
    (budget : Proof Δ (funds A N s w))
    (base : Proof Δ (stage A a N p (mid N s x (lengthTwo k)) (post N s x k) d w .zero))
    (lt : Proof Δ (Internal.lower (.unary .succ k) j)) :
    Proof Δ (stage A a N p (mid N s x (lengthTwo k)) (post N s x k) d w j) := by
  let b := mid N s x (lengthTwo k)
  let out := post N s x k
  let P := prefixClaim A (rise a) (rise N) (rise p) (rise b) (rise out) (rise d) (rise w)
    (rise k) (.var 0)
  have allRows : Proof (funds A N s w :: Δ) (.all P) := by
    refine .induction P (freePrefix _ _ _ _ _ _ _ _ _ _) ?_ ?_
    · simp only [P,prefixClaim,Internal.lower,Formula.instantiate,Formula.subst,substStage,
        Term.subst_binary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (PRA.under _ (PRA.under _ base))
    · simp only [P,prefixClaim,Internal.lower,atSuccessor,Formula.subst,substStage,
        Term.subst_binary,Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      have e : rise (lengthTwo k) = lengthTwo (rise k) := by
        simp only [lengthTwo,rise,Term.rename_unary]
      unfold b out
      rw [Cert.riseMid,e,risePost]
      refine .impIntro (advance A (s := rise s) (x := rise x) (j := .var 0) ?_
        (.logical (.premise .zero)))
      rw [← riseFunds]
      exact .logical (.premise (.succ .zero))
  have h := Proof.allElim j (Proof.impElim (.impIntro allRows) budget)
  simp only [P,prefixClaim,Internal.lower,Formula.instantiate,Formula.subst,substStage,
    Term.subst_binary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] at h
  exact .impElim h lt

def finalBoard (N b k : Term n) :
    Proof Δ (.eq (board N b (loop N b (lengthTwo k)) (.unary .succ k))
      (loop N b (lengthTwo k))) :=
  (mapTwo .pairCode (.refl _) (mapOne .rightCode (loopNext N b (.unary .succ k)).symmEq)).eqTrans
    (PairRange.allPairs _)

def moveBoard (e : Proof Δ (.eq s t))
    (rows : Proof Δ (Context.checks N p s log y ctx xs cs)) :
    Proof Δ (Context.checks N p t log y ctx xs cs) := by
  have cfg := mapTwo .pairCode (Proof.refl (Δ := Δ) N) (mapTwo .pairCode (Proof.refl p)
    (mapTwo .pairCode e.symmEq (Proof.refl log)))
  have B := mapTwo .pairCode (mapTwo .pairCode cfg (Proof.refl y))
    (Proof.refl (pair ctx (pair xs cs)))
  exact .conjIntro (.conjLeft rows) (.conjIntro (.conjLeft (.conjRight rows))
    ((mapTwo (Inputs.check (Inputs.inspect Context.test)) (.refl _) B).eqTrans
      (.conjRight (.conjRight rows))))

def completed (A : F) (x k stack trees : Term n)
    (budget : Proof Δ (funds A N s w))
    (old : Proof Δ (Context.usable N p s log w (neg (goal A)) d c)) :
    let b := mid N s x (lengthTwo k)
    let j := Term.unary .succ k
    let z := run A j (seed A w d c log stack trees) N b d w
    Proof Δ (Context.checks N p (post N s x k) (book z) (frame w j)
      (contextAt A j) (stackAt d (count b) w j) (proofs z)) :=
  moveBoard (finalBoard _ _ _)
    (through A budget (firstStage A x k stack trees old) (withinSelf _))
end Minimum.Build

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
