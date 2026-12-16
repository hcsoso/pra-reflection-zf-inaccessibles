import TimeTravelZF.ArchiveReturn

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past : Term n}

variable {driver : Program 4}

def nextAnn (N s g f ctx pc w xs l a : Term n) :=
  let m := token N s g pc w xs l
  let t := pick (push (neg f) ctx) (push m a) f
  push (moved (Birth.fresh N (Exit.start N s g)) (Exit.page N s g) t) a

def cutClash (old : Checked Δ driver p i g s (cutCell f ctx l (Exit.clashCell f ctx)) ctx pc w xs a)
    (hit : Proof Δ (mem ctx f)) :
    let N := (source driver).budget p
    let x := pick (push (neg f) ctx) (Exit.saved N s g (Exit.branch pc w) xs) f
    Checked Δ driver p (.unary .succ (.unary .succ i)) (Exit.trace N s g) (Exit.returned N s g)
      l (push f ctx) (.unary .succ pc) (Exit.branch pc w)
      (shifted x (markIndex N s g) xs) (nextAnn N s g f ctx pc w xs l a) :=
  clashWith old.right (Denials.newestCut old.state) (freeze g old.inputs) (memTail _ hit)

def keepClash (old : Checked Δ driver p i g s (cutCell f ctx l (keepAddr ctx h f)) ctx pc w xs a)
    (sub : Proof Δ (Travel.sub h (push (neg f) ctx)))
    (negative : Proof Δ (mem h (neg f))) (positive : Proof Δ (mem h f)) :
    let N := (source driver).budget p
    let c := push (neg f) ctx
    let code := Exit.saved N s g (Exit.branch pc w) xs
    let m := token N s g pc w xs l
    let x := pick h (Reindex.subset c h code) f
    let t := pick h (Reindex.subset c h (push m a)) f
    Checked Δ driver p (.unary .succ (.unary .succ (.unary .succ i))) (lastTape N s g)
      (lastBoard N s g) l (push f ctx) (.unary .succ pc) (Exit.branch pc w)
      (shifted x (markIndex N s g) xs)
      (push (moved (Birth.fresh N (Exit.start N s g)) (Exit.page N s g) t) a) := by
  let dst := Exit.dst ((source driver).budget p) s g
  have chosen := Denials.keep (Exit.moves s g) negative (Denials.newestCut old.state)
  have kept := waitDraw (index dst (Exit.moves s g)) .one (freeze g old.inputs)
  exact clashWith (old.right.keep sub) chosen kept positive

end TreeScan.Travel.Inputs.Archive

end TimeTravelZF.Aux.Replay.Numeric.Internal
