import TimeTravelZF.KeepAdvance

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Reindex
open Script.Scan Anchor Lowering Exit
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f : Term n}

def clashAddr (f h : Term n) := Stock.cellTerm .zero (push .zero f) h .zero .zero

def resumeClash (state : Proof Δ (onTape N p i g s (child (clashAddr f h) pc w xs)))
    (sel : Proof Δ (selected h xs (neg f) (denial y t frame deps)))
    (pos : Proof Δ (selected h xs f arg))
    (ret : Return Δ N s y t j a d u v y) :
    Proof Δ (onTape N p (.unary .succ i) (push (Travel.move y t y t j) g)
      (result s a d u v j t) (Exit.next (tableAt p) frame deps arg j)) := by
  have e := project (Δ := Δ) .zero 0 f h .zero .zero pc w xs
  have ok := Proof.conjLeft (Proof.conjRight state)
  have out := Exit.clashStep (tableAt p) ok e sel ret
  have sent := mapTwo sendCode (getEq pos) (.refl (.unary .succ j))
  have cmd := mapTwo .pairCode (.refl (Exit.target (tableAt p) frame))
    (mapTwo .pairCode (.refl frame) (mapTwo .nodeCode sent (.refl deps)))
  have eq := (Proof.conjLeft out).eqTrans
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) cmd))
  exact progress state (q := 0) (by decide) (liveControl .zero 0 f h .zero .zero pc w xs) e.tag
    (.conjIntro eq (.conjRight out))

def keepClash
    (state : Proof Δ (onTape N p i g s (control 1 h ctx (clashAddr f h) pc w xs)))
    (enough : Proof Δ (room s))
    (negHit : Proof Δ (mem h (neg f))) (posHit : Proof Δ (mem h f))
    (sel : Proof Δ (selected ctx xs (neg f) (denial y t frame deps)))
    (pos : Proof Δ (selected ctx xs f arg))
    (reserve : Reserve Δ N s y t j a d u v k) (credit : Proof Δ (Internal.lower k .one)) :
    Proof Δ (onTape N p (.unary .succ (.unary .succ i))
      (push (Travel.move y t y t j) (moveList g s))
      (result (board N g s) a d u v j t) (Exit.next (tableAt p) frame deps arg j)) :=
  resumeClash (keepStep state enough) (retain negHit sel) (retain posHit pos)
    (Birth.positiveReturn (index s g) reserve credit (.succNotZero .zero))

def cutAt (state : Proof Δ (onTape N p i g s (cutCtl f ctx l r pc w xs)))
    (enough : Proof Δ (room s)) :
    Proof Δ (onTape N p (.unary .succ i) (Exit.moves s g) (dst N s g)
      (rightControl N s g l r pc w xs)) :=
  progress state (q := 2) (by decide) (liveControl (.numeral 3) 2 f ctx l r pc w xs)
    (project (.numeral 3) 2 f ctx l r pc w xs).tag
    (Exit.enter (tableAt p) f ctx l r pc w xs (.conjLeft (.conjRight state)) enough)

end TreeScan.Travel.Reindex

end TimeTravelZF.Aux.Replay.Numeric.Internal
