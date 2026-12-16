import TimeTravelZF.TripAgreementProofTreeDepthColorSelect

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
namespace Color
open Ledger (related)

def pairLaw : Law where
  claim g i p := .imp (mem (Grid.row g i) p) (.conj (.eq i (fst p)) (mem g (snd p)))
  free _ _ _ := .imp (.eq _ _) (.conj (.eq _ _) (.eq _ _))
  subst := by
    intros
    simp only [mem,Grid.row,mapped,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one]

def pairRules : pairLaw.Rules where
  nil i p := .impIntro (.absurd (.impElim (nilFalse p) (changeMem (mappedNil _ _).symmEq assumeEq)))
  cons := by
    intro m Γ x g i p ih
    let P := mem (Grid.row (push x g) i) p
    have hit : Proof (P :: Γ) P := assumeEq
    refine .impIntro (splitMem (changeMem (rowCons _ _ _).symmEq hit) (.impIntro ?_) (.impIntro ?_))
    · have e : Proof (.eq (pair i x) p :: P :: Γ) (.eq (pair i x) p) := assumeEq
      exact .conjIntro ((pairFields.left _ _).symmEq.eqTrans (mapOne .leftCode e))
        ((mapTwo Lists.member (.refl _) ((mapOne .rightCode e.symmEq).eqTrans
          (pairFields.right _ _))).eqTrans (memHead _ _))
    · let Q := mem (Grid.row g i) p
      have old := Proof.impElim (PRA.under Q (PRA.under P ih)) assumeEq
      exact .conjIntro (.conjLeft old) (memTail _ (.conjRight old))

def rowsLaw : Law where
  claim g h p := .imp (mem (Grid.rows g h) p) (.conj (mem g (fst p)) (mem h (snd p)))
  free _ _ _ := .imp (.eq _ _) (.conj (.eq _ _) (.eq _ _))
  subst := by
    intros
    simp only [mem,Grid.rows,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one]

def rowsRules : rowsLaw.Rules where
  nil h p := .impIntro (.absurd (.impElim (nilFalse p) (changeMem
    ((foldNil (.zero 1) rowsStep h).eqTrans (.equation (.zero _))).symmEq assumeEq)))
  cons := by
    intro m Γ x g h p ih
    let P := mem (Grid.rows (push x g) h) p
    have hit : Proof (P :: Γ) P := assumeEq
    refine .impIntro (splitCat (changeMem (rowsCons _ _ _).symmEq hit) ?_ ?_)
    · let Q := mem (Grid.row h x) p
      have a := Proof.impElim (pairLaw.prove (Δ := Q :: P :: Γ) pairRules h x p) assumeEq
      exact .conjIntro ((mapTwo Lists.member (.refl _) (Proof.conjLeft a).symmEq).eqTrans
        (memHead _ _)) (.conjRight a)
    · let Q := mem (Grid.rows g h) p
      have old := Proof.impElim (PRA.under Q (PRA.under P ih)) assumeEq
      exact .conjIntro (memTail _ (.conjLeft old)) (.conjRight old)

def indexBound (hit : Proof Δ (mem (indices d) i)) : Proof Δ (validAt d i) := by
  have pos := Reindex.search hit
  have bound := replaceBound (rangeSize _) (.refl _) (Grid.inside pos)
  have e := (Inputs.value (rangeSlot bound)).symmEq.eqTrans (Inputs.value pos)
  exact replaceBound (.refl _) (mapOne .succ e) bound

def ungrid {test : Program 2} (hit : Proof Δ (mem (Grid.address test d g) (pair i j))) :
    Proof Δ (.conj (validAt d i) (.conj (validAt d j) (Grid.passes test (pair i j) g))) := by
  have h := unselect (changeMem (selectEq _ _ _).symmEq hit)
  have rows := Proof.impElim (rowsLaw.prove rowsRules _ _ _) (Proof.conjLeft h)
  exact .conjIntro (replaceBound (.refl _) (mapOne .succ (pairFields.left _ _)) (indexBound (.conjLeft rows)))
    (.conjIntro (replaceBound (.refl _) (mapOne .succ (pairFields.right _ _)) (indexBound (.conjRight rows)))
      (.conjRight h))

end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
