import TimeTravelZF.DenyTwice

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Denials
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

variable {test : Program 4} {key : Term n}

def nestedTree (f ctx : Term n) :=
  cutCell (neg f) ctx (clashAddr f (push (neg f) ctx))
    (clashAddr (neg f) (push (neg (neg f)) ctx))

/-- The cut creates the outer denial. The older denial survives the
draw, travels in the reply, then runs on the resulting board. -/
def nestedCut (old : Funding.Ready Δ test p i g s (nestedTree f ctx) pc w xs)
    (inner : Proof Δ (chosen ((source test).budget p) p s ctx xs y t j a d u v key f l frame deps))
    (pos : Proof Δ (Exit.selected ctx xs f arg)) :
    let N := (source test).budget p
    let q := Exit.start N s g
    let b := Birth.fresh N q
    let m := Birth.count q
    let off := Term.unary .succ m
    let page := Exit.page N s g
    let Y := plus (width page) y
    let T := plus (width page) t
    let tape := push (Travel.move m off m off m) (Exit.moves s g)
    let back := result (Exit.dst N s g) b (Birth.mark N q) page b m off
    Funding.Ready Δ test p (.unary .succ (.unary .succ (.unary .succ i)))
      (push (Travel.move Y T Y T j) tape)
      (result back (copy a (width page) (cap b)) (copy d (width page) (cap b)) u v j T)
      l (.unary .succ key) (Exit.branch key frame) (shifted arg j deps) := by
  have start : Funding.Ready Δ test p i g s (cutCell (neg f) ctx
      (clashAddr f (push (neg f) ctx)) (clashAddr (neg f) (push (neg (neg f)) ctx))) pc w xs := old
  exact twice start.right (newestCut start) (olderCut g pc w (negDifferent (neg f)) inner) pos

end TreeScan.Travel.Denials

end TimeTravelZF.Aux.Replay.Numeric.Internal
