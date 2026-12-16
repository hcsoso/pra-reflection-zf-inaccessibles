import TimeTravelZF.DenySelect

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Denials
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

variable {test : Program 4} {key key' frame' deps' y' t' j' a' d' u' v' : Term n}

def reply (y t key frame deps : Term n) := denial y t (Exit.branch key frame) deps

def argument (h : Term n)
    (outer : Proof Δ (chosen N p s ctx xs y t j a d u v key (neg f) r frame deps))
    (inner : Proof Δ (chosen N p s ctx xs y' t' j' a' d' u' v' key' f l frame' deps')) :
    Proof Δ (chosen N p (result s a d u v j t) (push (neg f) h)
      (shifted (reply y' t' key' frame' deps') j deps)
      (plus (width u) y') (plus (width u) t') j' (copy a' (width u) (cap a))
      (copy d' (width u) (cap a)) u' v' key' f l frame' deps') := by
  have call := Proof.conjRight (Proof.conjRight outer)
  have move := transfer (.conjRight (.conjRight inner)) call (direct f)
  have e := send (y := y') (t := t') (Exit.branch key' frame') deps' call
  exact .conjIntro (foundHead _ (.refl _)) (.conjIntro
    ((newest _ _ _ _).eqTrans (mapOne .succ e)) move)

/-- A denial passed as an argument becomes the next caller. The second
trip uses the shifted endpoints and the original saved counter. -/
def twice (old : Funding.Ready Δ test p i g s (clashAddr (neg f) ctx) pc w xs)
    (outer : Proof Δ (chosen ((source test).budget p) p s ctx xs y t j a d u v key
      (neg f) (clashAddr f (push (neg f) h)) frame deps))
    (inner : Proof Δ (chosen ((source test).budget p) p s ctx xs y' t' j' a' d' u' v' key' f l frame' deps'))
    (pos : Proof Δ (Exit.selected h deps f arg)) :
    let Y := plus (width u) y'
    let T := plus (width u) t'
    let tape := push (Travel.move y t y t j) g
    let next := result s a d u v j t
    Funding.Ready Δ test p (.unary .succ (.unary .succ i)) (push (Travel.move Y T Y T j') tape)
      (result next (copy a' (width u) (cap a)) (copy d' (width u) (cap a)) u' v' j' T)
      l (.unary .succ key') (Exit.branch key' frame') (shifted arg j' deps') := by
  have first := clash old outer (.conjLeft (.conjRight inner))
  exact clash first (argument h outer inner) (older _ (negDifferent f) pos)

def fromPage (arg a d v j z : Term n) (ne : Proof Δ (Formula.eq h (neg f)).neg)
    (hit : Proof Δ (found ctx (neg f)))
    (sel : Proof Δ (Exit.selected ctx deps (neg f) (reply y t key frame deps')))
    (old : Proof Δ (frozen N p s u y t i b c past pivot key f l)) :
    Proof Δ (chosen N p (result s a d u v j z) (push h ctx) (shifted arg j deps)
      y t i b c past pivot key f l frame deps') :=
  .conjIntro (foundTail h hit) (.conjIntro (older _ ne sel) (recover _ _ _ _ _ old))

end TreeScan.Travel.Denials

end TimeTravelZF.Aux.Replay.Numeric.Internal
