import TimeTravelZF.ArchiveReference

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past : Term n}

namespace Ledger
variable {driver : Program 4} {book ann : Term n}

/-- A received denial is selected at the new head. Its saved entry can
be later than the entry just restored. -/
def callbackRef (b u t h a f : Term n) (ref : Proof Δ (refers book t k ctx ann)) :
    Proof Δ (refers book (pick (push (neg f) h) (push (moved b u t) a) (neg f)) k ctx ann) :=
  pushed _ _ _ (carried _ _ ref)

def State.cutClash (old : State Δ driver p i g s (cutCell f ctx l (Exit.clashCell f ctx)) ctx pc w xs a book)
    (hit : Proof Δ (mem ctx f)) :
    let N := (source driver).budget p
    let x := pick (push (neg f) ctx) (Exit.saved N s g (Exit.branch pc w) xs) f
    State Δ driver p (.unary .succ (.unary .succ i)) (Exit.trace N s g) (Exit.returned N s g)
      l (push f ctx) (.unary .succ pc) (Exit.branch pc w)
      (shifted x (markIndex N s g) xs) (nextAnn N s g f ctx pc w xs l a)
      (insert N s g ctx xs a book) :=
  ⟨Archive.cutClash old.checked hit,trip _ _ _ _ _ _ old.right.pages⟩

def State.keepClash (old : State Δ driver p i g s (cutCell f ctx l (keepAddr ctx h f)) ctx pc w xs a book)
    (sub : Proof Δ (Travel.sub h (push (neg f) ctx)))
    (negative : Proof Δ (mem h (neg f))) (positive : Proof Δ (mem h f)) :
    let N := (source driver).budget p
    let c := push (neg f) ctx
    let code := Exit.saved N s g (Exit.branch pc w) xs
    let m := token N s g pc w xs l
    let x := pick h (Reindex.subset c h code) f
    let t := pick h (Reindex.subset c h (push m a)) f
    State Δ driver p (.unary .succ (.unary .succ (.unary .succ i))) (lastTape N s g)
      (lastBoard N s g) l (push f ctx) (.unary .succ pc) (Exit.branch pc w)
      (shifted x (markIndex N s g) xs)
      (push (moved (Birth.fresh N (Exit.start N s g)) (Exit.page N s g) t) a)
      (insert N s g ctx xs a book) :=
  ⟨Archive.keepClash old.checked sub negative positive,trip _ _ _ _ _ _ (old.right.keep sub).pages⟩

end Ledger

end TreeScan.Travel.Inputs.Archive

end TimeTravelZF.Aux.Replay.Numeric.Internal
