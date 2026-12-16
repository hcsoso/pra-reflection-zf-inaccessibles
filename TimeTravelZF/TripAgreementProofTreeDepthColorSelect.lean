import TimeTravelZF.TripAgreementProofTreeDepthLedgerBind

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

def chosenLaw (test : Program 2) : Law where
  claim g p y := .imp (mem (chosen test g p) y) (.conj (mem g y) (Grid.passes test y p))
  free _ _ _ := .imp (.eq _ _) (.conj (.eq _ _) (.eq _ _))
  subst := by intros; simp only [mem,Grid.passes,chosen,Formula.subst,Term.subst_binary,Term.subst_one]

def chosenRules (test : Program 2) : (chosenLaw test).Rules where
  nil p y := by
    exact .impIntro (.absurd (.impElim (nilFalse y) (changeMem
      ((foldNil (.zero 1) (selectStep test) p).eqTrans (.equation (.zero _))).symmEq assumeEq)))
  cons := by
    intro m Γ x g p y ih
    let P := mem (chosen test (push x g) p) y
    have hit : Proof (P :: Γ) P := assumeEq
    refine .impIntro (Orient.split (Grid.passes test x p) ?_ ?_)
    · have yes : Proof (Grid.passes test x p :: P :: Γ) (Grid.passes test x p) := assumeEq
      have e := changeMem (Grid.take yes g).symmEq (PRA.under _ hit)
      refine splitMem e (.impIntro ?_) (.impIntro ?_)
      · exact .conjIntro ((mapTwo Lists.member (.refl _) (Proof.symmEq assumeEq)).eqTrans (memHead _ _))
          ((mapTwo test (Proof.symmEq assumeEq) (.refl _)).eqTrans (PRA.under _ yes))
      · have old := Proof.impElim (PRA.under (mem (chosen test g p) y)
          (PRA.under (Grid.passes test x p) (PRA.under P ih))) assumeEq
        exact .conjIntro (memTail _ (.conjLeft old)) (.conjRight old)
    · have no : Proof ((Grid.passes test x p).neg :: P :: Γ) (Grid.passes test x p).neg :=
        .logical (.premise .zero)
      have e := changeMem (Grid.skip no g).symmEq (PRA.under _ hit)
      have old := Proof.impElim (PRA.under _ (PRA.under P ih)) e
      exact .conjIntro (memTail _ (.conjLeft old)) (.conjRight old)

def unselect {test : Program 2} (hit : Proof Δ (mem (chosen test g p) y)) :
    Proof Δ (.conj (mem g y) (Grid.passes test y p)) :=
  .impElim ((chosenLaw test).prove (chosenRules test) g p y) hit

def removeLaw : Law where
  claim g h y := .imp (mem (cat g h) y) (.imp (mem g y).neg (mem h y))
  free _ _ _ := .imp (.eq _ _) (.imp (.imp (.eq _ _) .falsum) (.eq _ _))
  subst := by intros; simp only [mem,cat,Formula.neg,Formula.subst,Term.subst_binary,Term.subst_one]

def removeRules : removeLaw.Rules where
  nil h y := .impIntro (.impIntro (changeMem (catNil h).symmEq (.logical (.premise (.succ .zero)))))
  cons := by
    intro m Γ x g h y ih
    let P := mem (cat (push x g) h) y
    let Q := (mem (push x g) y).neg
    have no : Proof (Q :: P :: Γ) Q := .logical (.premise .zero)
    have hit : Proof (Q :: P :: Γ) P := .logical (.premise (.succ .zero))
    refine .impIntro (.impIntro (splitMem (changeMem (catCons _ _ _).symmEq hit)
      (.impIntro (.absurd (.impElim (PRA.under _ no) ?_))) (.impIntro ?_)))
    · exact (mapTwo Lists.member (.refl _) (Proof.symmEq assumeEq)).eqTrans (memHead _ _)
    · exact .impElim (.impElim (PRA.under _ (PRA.under Q (PRA.under P ih))) assumeEq)
        (.impIntro (.impElim (PRA.under _ (PRA.under _ no)) (memTail _ assumeEq)))

def splitCat {R : Formula n} (hit : Proof Δ (mem (cat g h) y))
    (left : Proof (mem g y :: Δ) R) (right : Proof (mem h y :: Δ) R) : Proof Δ R :=
  Orient.split (mem g y) left (.impElim (PRA.under _ (.impIntro right))
    (.impElim (PRA.under _ (.impElim (removeLaw.prove removeRules g h y) hit)) (.logical (.premise .zero))))

end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
