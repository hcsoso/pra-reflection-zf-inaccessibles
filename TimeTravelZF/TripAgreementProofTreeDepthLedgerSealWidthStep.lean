import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealWidth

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
namespace Seal.WidthCheck

def carry (u k : Term n) (ok : Proof Δ (sized g a)) :
    Proof Δ (sized g (Travel.copy a (width u) k)) := by
  have info := carried (Δ := Δ) a (width u) k
  have len := (mapOne Lists.size info.hist).eqTrans (.conjLeft (shiftedHistory _ .zero _))
  exact give ((mapTwo Lists.lookup (.refl _) info.time).eqTrans (.conjLeft ok))
    (len.eqTrans (.conjRight ok))

def paste (a d v j z : Term n) (old : Proof Δ (points (fst s) (dots s)))
    (past : Proof Δ (points (fst s) (fst u))) :
    Proof Δ (points (fst s) (dots (result s a d u v j z))) := by
  suffices step : ∀ (P : Formula n) (i : Term n), Proof (P :: Δ)
      (inRange (dots (result s a d u v j z)) i) → Proof (P :: Δ)
      (Entries.valid (Test.code schema) (fst s) (Env.get (dots (result s a d u v j z)) i)) from
    Entries.build (.impIntro (step _ _ assumeEq))
  intro P i lt
  have hit := changeMem (resultDots _ _ _ _ _ _ _).symmEq (Color.slotMem (Inputs.available lt))
  refine Color.splitCat hit ?_ ?_
  · exact Entries.get (PRA.under _ (PRA.under P past)) (Reindex.search assumeEq)
  · have src := Color.unmap carryDot (dots s) (pair (width u) (cap a))
      (x := Env.get (dots (result s a d u v j z)) i)
      (Δ := mem (carriedList s u a) (Env.get (dots (result s a d u v j z)) i) :: P :: Δ) assumeEq
    exact (mapTwo (Test.code schema) (.conjRight src) (.refl _)).eqTrans
      (emit (carry u (cap a) (get (PRA.under _ (PRA.under P old))
        (Inputs.available (.conjLeft src)))))

def trip (a d v j z : Term n) (ok : Proof Δ (valid s))
    (hit : Proof Δ (Travel.slot (fst s) k u)) :
    Proof Δ (valid (result s a d u v j z)) := by
  have ar : Proof Δ (.eq (fst (result s a d u v j z)) (fst s)) := pairFields.left _ _
  have past := decodePage (Entries.get (Proof.conjRight ok) hit)
  exact .conjIntro (reindex ar (.refl _) (paste _ _ _ _ _ (.conjLeft ok) past))
    (reindex ar ar (.conjRight ok))


def run {p : Program 3} {st : Term n} (G : Growth p) (k : Term n)
    (start : Proof Δ (.eq (.ternary p .zero st N) s)) (h : Proof Δ (valid s)) :
    Proof Δ (valid (.ternary p k st N)) := by
  let A := valid (.ternary p (.var 0) (rise st) (rise N))
  have all : Proof Δ (.all A) := by
    refine .induction A (.conj (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,valid,points,pages,dots,Entries.allAt,
        Inputs.passes,Inputs.bad,size,pair,fst,snd,
        Formula.instantiate,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact move start h
    · simp only [A,valid,points,pages,dots,Entries.allAt,
        Inputs.passes,Inputs.bad,size,pair,fst,snd,
        atSuccessor,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (move (G.step (rise N) (rise st) (.var 0)).2 (birth _ _ (.logical (.premise .zero))))
  simpa only [A,valid,points,pages,dots,Entries.allAt,
        Inputs.passes,Inputs.bad,size,pair,fst,snd,
    Formula.instantiate,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim k all

def draw (N x k : Term n) (h : Proof Δ (valid s)) :
    Proof Δ (valid (output N s x k)) :=
  run growLoop k (loopZero N (mid N s x k)) (run growIns k (beginIns N s x k)
    (transfer (prepareDots N s x k) (preparePages N s x k) h))


end Seal.WidthCheck
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
