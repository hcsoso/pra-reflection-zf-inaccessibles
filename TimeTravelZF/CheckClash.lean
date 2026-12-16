import TimeTravelZF.CheckDenial

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

namespace Annotation
variable {driver : Program 4}

/-- Only the two membership tests and the aligned lists are needed.
Every return coordinate is a term in the selected annotation. -/
def clash (old : Funding.Ready Δ driver p i g s (clashAddr f ctx) pc w xs)
    (checked : Proof Δ (aligned test (world ((source driver).budget p) p s) ctx xs a))
    (negative : Proof Δ (mem ctx (neg f))) (positive : Proof Δ (mem ctx f)) :
    let t := pick ctx a (neg f)
    let y := keyDot t
    let z := markDot t
    let j := origin t
    Funding.Ready Δ driver p (.unary .succ i) (push (Travel.move y z y z j) g)
      (result s (keyData t) (markData t) (Annotation.page t) (Annotation.pivot t) j z)
      (left t) (.unary .succ (counter t)) (Exit.branch (counter t) (Annotation.frame t))
      (shifted (pick ctx xs f) j (Annotation.deps t)) :=
  Denials.clash old (choose checked negative) (.conjLeft (select checked positive))

def afterKeep (old : Funding.Ready Δ driver p i g s (unaryCell 1 h ctx (clashAddr f h)) pc w xs)
    (checked : Proof Δ (aligned test (world ((source driver).budget p) p s) ctx xs a))
    (sub : Proof Δ (Travel.sub h ctx))
    (negative : Proof Δ (mem h (neg f))) (positive : Proof Δ (mem h f)) :
    let t := pick h (Reindex.subset ctx h a) (neg f)
    let y := keyDot t
    let z := markDot t
    let j := origin t
    let next := board ((source driver).budget p) g s
    Funding.Ready Δ driver p (.unary .succ (.unary .succ i))
      (push (Travel.move y z y z j) (moveList g s))
      (result next (keyData t) (markData t) (Annotation.page t) (Annotation.pivot t) j z)
      (left t) (.unary .succ (counter t)) (Exit.branch (counter t) (Annotation.frame t))
      (shifted (pick h (Reindex.subset ctx h xs) f) j (Annotation.deps t)) := by
  have env := keep checked sub
  have entry := choose env negative
  have ready := Denials.advance (index s g) .zero (Proof.conjRight (Proof.conjRight entry))
  exact Denials.clash old.keep (.conjIntro (.conjLeft entry)
    (.conjIntro (.conjLeft (.conjRight entry)) ready)) (.conjLeft (select env positive))

end Annotation

end TreeScan.Travel.Inputs

end TimeTravelZF.Aux.Replay.Numeric.Internal
