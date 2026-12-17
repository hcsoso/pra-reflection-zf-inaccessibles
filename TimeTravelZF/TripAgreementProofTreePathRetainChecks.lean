import TimeTravelZF.TripAgreementProofTreeDepthDeepContext
import TimeTravelZF.TripAgreementProofTreePathRetainInduction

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
namespace Path
open PairRange

namespace Retain

open RebuildRows
variable {key H out : Term n} {rev : Bool} {op : Program 2}

/-- A node check has a local condition and recursive checks on exactly
the children selected by its formula tag. -/
inductive Layout where
  | empty | board | labels | seal

structure Check where
  step : Program 3
  layout : Layout

namespace Check
def params (D : Check) (key s : Term n) :=
  match D.layout with
  | .empty => Term.zero
  | .board => s
  | .labels => pair key s
  | .seal => pair (fst key) (pair (snd key) s)

def ok (D : Check) (key s c : Term n) :=
  Formula.eq (.binary (paramCourse D.step) c (D.params key s)) .one

def childrenAt (D : Check) (key s f a b : Term n) :=
  Formula.conj (.imp (.eq (hd f) (.numeral 9)) (.conj (D.ok key s a) (D.ok key s b)))
    (.conj (.imp (.eq (hd f) (.numeral 10)) (D.ok key s a))
      (.imp (.eq (hd f) (.numeral 11)) (D.ok key s a)))

def change {D : Check} (e : Proof Δ (.eq a c)) (old : Proof Δ (D.ok key s c)) :
    Proof Δ (D.ok key s a) :=
  (mapTwo (paramCourse D.step) e (.refl _)).eqTrans old

/-- The local condition may depend on the whole formula. Reading it
from the source happens before any recursive hypotheses are used. -/
structure Preserved (D : Check) where
  read : ∀ {n : Nat} {Δ : List (Formula n)} {N p s log y g x c key : Term n},
    Proof Δ (valid N p s log y g x c) → Proof Δ (D.ok key s c) →
      Proof Δ (D.childrenAt key s g (lhs c) (rhs c))
  make : ∀ {n : Nat} {Δ : List (Formula n)} {rev : Bool} {op : Program 2}
    {N p s log y g x c key t h v f a b : Term n},
    Proof Δ (direction rev op t h v f y g) → Proof Δ (valid N p s log y g x c) →
    Proof Δ (D.ok key s c) → Proof Δ (D.childrenAt key s f a b) →
      Proof Δ (D.ok key s (node (header f x v (pointer c)) a b))

open Depth

def inspection : Check := ⟨Inspect.step,.board⟩
def deep : Check := ⟨Deep.step,.empty⟩

def inspectProof : Preserved inspection where
  read tree chk := .conjRight (Inspect.read tree chk)
  make dir tree chk kids :=
    Inspect.make _ _ (.conjIntro
      (Atomic.change (Signature.reverse (Direction.compatibleAt dir)) (.conjLeft (Inspect.read tree chk))) kids)

def truth (dir : Proof Δ (direction rev op t h v f y g)) (old : Proof Δ (Truth.entry y g x)) :
    Proof Δ (Truth.entry v f x) := by
  have link := Direction.numbers dir
  refine .conjIntro (Truth.change link (.conjLeft old)) (.impIntro ?_)
  let A := Formula.eq (hd f) (.numeral 11)
  have tag := (PRA.under A (Direction.tagAt dir)).eqTrans assumeEq
  exact Truth.moveBody (PRA.under A link) (.refl _)
    (.impElim (PRA.under A (.conjRight old)) tag)

def deepProof : Preserved deep where
  read tree chk := .conjRight (Deep.read tree chk)
  make dir tree chk kids :=
    Deep.make _ _ (.conjIntro (truth dir (.conjLeft (Deep.read tree chk))) kids)

end Check

end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
