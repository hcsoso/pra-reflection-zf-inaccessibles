import TimeTravelZF.TripAgreementProofTreeDepthColorRun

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

namespace Boards

def firstPage (N : Term n) := pair .zero (pair (pair .zero .zero) (pair N .zero))
def secondPage (N : Term n) := pair (push (leftDot N) .zero)
  (pair (pair (push (pair .zero .zero) .zero) .zero) (pair N .zero))
def pagesEq (N : Term n) :
    Proof Δ (.eq (fst (Anchor.initial N)) (push (firstPage N) (push (secondPage N) .zero))) := by
  let ys : Fin 1 → Term n := Fin.cases N Fin.elim0
  have p : Proof Δ (.eq (.app (.proj 0) ys) N) := .equation (.proj 0 ys)
  have z : Proof Δ (.eq (.app (.zero 1) ys) .zero) := .equation (.zero ys)
  have o := unaryComp .succ _ ys z
  have ctl := binaryComp .pairCode _ _ ys p z
  have l := binaryComp .pairCode _ _ ys o (binaryComp .pairCode _ _ ys z ctl)
  have zz := binaryComp .pairCode _ _ ys z z
  have f := binaryComp .pairCode _ _ ys z (binaryComp .pairCode _ _ ys zz ctl)
  have g := binaryComp .pairCode _ _ ys (binaryComp .nodeCode _ _ ys zz z) z
  have r := binaryComp .pairCode _ _ ys (binaryComp .nodeCode _ _ ys l z)
    (binaryComp .pairCode _ _ ys g ctl)
  have both := binaryComp .nodeCode _ _ ys f (binaryComp .nodeCode _ _ ys r z)
  exact (mapOne .leftCode (binaryComp .pairCode _ _ ys both (.refl _))).eqTrans (pairFields.left _ _)

def castEntries {q : Program 2} (eq : Proof Δ (.eq g h)) (ok : Proof Δ (Entries.allAt q h s)) :
    Proof Δ (Entries.allAt q g s) :=
  (mapTwo (Inputs.check (Entries.step q)) (mapOne Lists.size eq)
    (mapTwo .pairCode eq (.refl _))).eqTrans ok

def single {q : Program 2} (h : Proof Δ (Entries.valid q s x)) :
    Proof Δ (Entries.allAt q (push x .zero) s) :=
  castEntries (snocNil _).symmEq (Entries.append (Entries.nil _ _) h)

def double {q : Program 2} (l : Proof Δ (Entries.valid q s x)) (r : Proof Δ (Entries.valid q s y)) :
    Proof Δ (Entries.allAt q (push x (push y .zero)) s) :=
  castEntries ((snocCons x .zero y).eqTrans (mapTwo .nodeCode (.refl _) (snocNil _))).symmEq
    (Entries.append (single l) r)

def self (pos : Proof Δ (Travel.slot (dots s) i a)) :
    Proof Δ (Entries.valid Color.test s (pair i i)) := by
  have lt := Grid.inside pos
  exact Color.give (Color.cast (pairFields.left _ _).symmEq (pairFields.right _ _).symmEq
    (.conjIntro lt (.conjIntro lt (Ledger.reflex _ (.refl _)))))

def first (e : Proof Δ (.eq g (push x h))) : Proof Δ (Travel.slot g .zero x) :=
  cellSlot ((dropZero _).eqTrans e)
def second (e : Proof Δ (.eq g (push x (push y h)))) : Proof Δ (Travel.slot g .one y) :=
  cellSlot ((dropNext .zero _).eqTrans ((popMap ((dropZero _).eqTrans e)).eqTrans (popNode _ _)))

end Boards
end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
