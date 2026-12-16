import TimeTravelZF.ArchiveCallback

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past : Term n}

namespace Ledger
variable {driver : Program 4} {book ann : Term n}

def priorRef (N s g ctx xs a book pc w l f : Term n)
    (old : Proof Δ (Exit.selected ctx a (neg f) (pick ctx a (neg f))))
    (ref : Proof Δ (refers book (pick ctx a (neg f)) k h ann)) :
    Proof Δ (refers (insert N s g ctx xs a book)
      (pick (push (neg f) ctx) (nextAnn N s g (neg f) ctx pc w xs l a) (neg f)) k h ann) := by
  have chosen := older (token N s g pc w xs l) (negDifferent (neg f)) old
  exact callbackRef _ _ _ _ _ _ (changeRef (value chosen) (earlier N s g ctx xs a ref))

/-- The first return transfers a denial. The second uses its earlier
ledger row. The conclusion keeps all archived environments checked. -/
def twice (old : State Δ driver p i g s (Denials.nestedTree f ctx) ctx pc w xs a book)
    (negative : Proof Δ (mem ctx (neg f))) (positive : Proof Δ (mem ctx f))
    (ref : Proof Δ (refers book (pick ctx a (neg f)) k h ann)) :
    let N := (source driver).budget p
    let l := clashAddr f (push (neg f) ctx)
    let inputs := Exit.saved N s g (Exit.branch pc w) xs
    let x := pick (push (neg (neg f)) ctx) inputs (neg f)
    let xs' := shifted x (markIndex N s g) xs
    let a' := nextAnn N s g (neg f) ctx pc w xs l a
    let c := push (neg f) ctx
    let t := pick c a' (neg f)
    let y := keyDot t
    let z := markDot t
    let j := origin t
    State Δ driver p (.unary .succ (.unary .succ (.unary .succ i)))
      (push (Travel.move y z y z j) (Exit.trace N s g))
      (result (Exit.returned N s g) (keyData t) (markData t) (Annotation.page t) (Annotation.pivot t) j z)
      (Annotation.left t) (push f h) (.unary .succ (counter t)) (Exit.branch (counter t) (Annotation.frame t))
      (shifted (pick c xs' f) j (Annotation.deps t))
      (push (moved (keyData t) (Annotation.page t) (pick c a' f)) ann)
      (insert N s g ctx xs a book) := by
  have first := State.cutClash (f := neg f) (l := clashAddr f (push (neg f) ctx)) old negative
  have hit := Proof.conjLeft (Proof.conjRight (select old.checked.inputs negative))
  exact first.clash (memHead _ _) (memTail _ positive) (priorRef _ _ _ _ _ _ _ _ _ _ _ hit ref)

end Ledger

end TreeScan.Travel.Inputs.Archive

end TimeTravelZF.Aux.Replay.Numeric.Internal
