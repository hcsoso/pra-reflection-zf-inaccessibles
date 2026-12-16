import TimeTravelZF.ExitRound

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Exit
open Script.Scan Anchor Lowering
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg : Term n}

/-- Both applications of advance run on their actual inputs. The second
receives the complete result of the first. No return guard or additional
draw permission is supplied between the applications. -/
def cutClash {ctx f : Term n} (w : Term n) (ok : Proof Δ (valid N g s))
    (room : Proof Δ (Internal.lower (Birth.amount s) (.unary .succ .one)))
    (budget : Proof Δ (Internal.lower N .one))
    (pos : Proof Δ (selected ctx xs f arg))
    (row : Proof Δ (Travel.slot p pc l)) :
    let c := cutCtl f ctx l (clashCell f ctx) pc w xs
    let z := advance N p (Anchor.packed g s c)
    Proof Δ (.conj (.eq (advance N p z)
      (Anchor.packed (trace N s g) (returned N s g) (resumed N s g l pc w xs arg)))
      (.conj (valid N (trace N s g) (returned N s g))
        (.eq (Birth.controls (returned N s g))
          (pair (.unary .pred (Birth.amount s)) (Birth.pin s))))) := by
  have first := enter p f ctx l (clashCell f ctx) pc w xs ok room
  have second := clashReturn p l pc w s g (.conjRight first) pos budget row
  have eq := mapThree (Numeric.advance logicalCode) (.refl N) (.refl p) (Proof.conjLeft first)
  exact .conjIntro (eq.eqTrans (.conjLeft second)) (.conjIntro (.conjRight second)
    ((restoredControls _ _ _ _ _ _ _).eqTrans (cutPage N g room)))

end TreeScan.Travel.Exit

end TimeTravelZF.Aux.Replay.Numeric.Internal
