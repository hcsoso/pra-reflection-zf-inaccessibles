import TimeTravelZF.TripAgreementProofTreeDepthLedgerFloydReverse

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

namespace Floyd

namespace Symmetry

def advance (d k : Term n) (old : Proof Δ (symmetric (Grid.stages d g k))) :
    Proof Δ (symmetric (Grid.stages d g (.unary .succ k))) := by
  refine build ?_
  intro A i j hit
  have row := Color.ungrid (changeMem (Grid.advance _ _ _).symmEq hit)
  have l := Proof.conjLeft row
  have r := Proof.conjLeft (Proof.conjRight row)
  have rev := PRA.under A old
  refine casesOf (expand hit) ?_ ?_
  · exact carry (PRA.under _ r) (PRA.under _ l) (read (PRA.under _ rev) assumeEq)
  · have sides := branchAssumption (Δ := A :: Δ)
      (Formula.conj (link (Grid.stages d g k) i k) (link (Grid.stages d g k) k j))
    exact bridge (PRA.under _ r) (PRA.under _ l)
      (read (PRA.under _ rev) (.conjRight sides)) (read (PRA.under _ rev) (.conjLeft sides))

def stages (d k : Term n) (old : Proof Δ (symmetric g)) :
    Proof Δ (symmetric (Grid.stages d g k)) := by
  let A := symmetric (Grid.stages (rise d) (rise g) (.var 0))
  have law : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,symmetric,Entries.allAt,Inputs.passes,Inputs.bad,size,Grid.stages,pair,
        Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
        dropRise,Term.subst,Fin.cases_zero]
      exact change (Grid.start _ _) old
    · simp only [A,symmetric,Entries.allAt,Inputs.passes,Inputs.bad,size,Grid.stages,pair,
        atSuccessor,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
        stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance _ _ assumeEq)
  simpa only [A,symmetric,Entries.allAt,Inputs.passes,Inputs.bad,size,Grid.stages,pair,
    Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
    dropRise,Term.subst,Fin.cases_zero] using Proof.allElim k law

def satSym (d g h : Term n) : Proof Δ (symmetric (fst (sat d g h))) :=
  change ((satEq _ _ _).eqTrans (Grid.closeEq _ _)) (stages _ _ (initial _ _))

def paste (s a d u v j z : Term n) : Proof Δ (symmetric (Travel.graph (result s a d u v j z))) :=
  change (Agreement.pasteEq _ _ _ _ _ _ _) (satSym _ _ _)

def birth (N s t : Term n) : Proof Δ (symmetric (Travel.graph (born N s t))) :=
  change ((Birth.graphEq _ _ _).eqTrans (mapOne .leftCode (Birth.updateEq _ _))) (satSym _ _ _)

def draw (N s x k : Term n) :
    Proof Δ (symmetric (Travel.graph (output N s x (.unary .succ k)))) := by
  have e := loopNext (Δ := Δ) N (mid N s x (.unary .succ k)) k
  exact change (mapOne .leftCode (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode e))))
    (birth _ _ _)

def reverse (ok : Proof Δ (symmetric (Travel.graph s))) (h : Proof Δ (boundedSame s i j)) :
    Proof Δ (boundedSame s j i) :=
  .conjIntro (.conjLeft (.conjRight h)) (.conjIntro (.conjLeft h) (read ok (.conjRight (.conjRight h))))

end Symmetry

end Floyd

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
