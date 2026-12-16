import TimeTravelZF.ExitBudget

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Exit
open Script.Scan Anchor Lowering
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg : Term n}

def negDifferent (f : Term n) : Proof Δ (Formula.eq (neg f) f).neg := by
  have lower : Proof Δ (Internal.lower (neg f) (.unary .succ f)) :=
    fitOfGap ((addComm _ (rightGap (.numeral 8) f)).eqTrans (nodeRightGap _ _).symmEq)
  exact .impIntro (.impElim (PRA.under _ (diffLive lower))
    ((mapTwo .sub assumeEq (.refl f)).eqTrans (diffSelf f)))

def clashCell (f ctx : Term n) :=
  Stock.cellTerm .zero (push .zero f) (push (neg f) ctx) .zero .zero

def returned (N s g : Term n) :=
  let q := start N s g
  let i := markIndex N s g
  result (dst N s g) (Birth.fresh N q) (Birth.mark N q) (page N s g)
    (Birth.fresh N q) i (.unary .succ i)

def trace (N s g : Term n) :=
  let i := markIndex N s g
  let j := Term.unary .succ i
  push (Travel.move i j i j i) (moves s g)

def resumed (N s g l pc w xs arg : Term n) :=
  pair (push l (.unary .succ pc)) (restored (branch pc w) xs arg (markIndex N s g))

def clashReturn (p l pc w s g : Term n) (ok : Proof Δ (valid N (moves s g) (dst N s g)))
    {ctx f : Term n}
    (pos : Proof Δ (selected ctx xs f arg)) (budget : Proof Δ (Internal.lower N .one))
    (row : Proof Δ (Travel.slot p pc l)) :
    let c := rightControl N s g l (clashCell f ctx) pc w xs
    Proof Δ (.conj (.eq (advance N p (Anchor.packed (moves s g) (dst N s g) c))
        (Anchor.packed (trace N s g) (returned N s g) (resumed N s g l pc w xs arg)))
      (valid N (trace N s g) (returned N s g))) := by
  let key := markIndex N s g
  let den := denial key (.unary .succ key) (branch pc w) xs
  have fld := project (Δ := Δ) .zero 0 f (push (neg f) ctx) .zero .zero
    (.binary skipLeft pc l) w (push den xs)
  have ret := Birth.drawReturn s (index s g) .zero budget
  have e := clashStep p ok fld (newest ctx xs (neg f) den) ret
  have argEq := getEq (older den (negDifferent f) pos)
  have sent := mapTwo sendCode argEq (.refl (.unary .succ key))
  have control := mapTwo .pairCode (branchTarget w row)
    (mapTwo .pairCode (.refl (branch pc w)) (mapTwo .nodeCode sent (.refl xs)))
  exact .conjIntro ((Proof.conjLeft e).eqTrans (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (.refl _) control))) (.conjRight e)

end TreeScan.Travel.Exit

end TimeTravelZF.Aux.Replay.Numeric.Internal
