import TimeTravelZF.KeepSync

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Reindex
open Script.Scan Anchor Lowering Exit
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f : Term n}

variable {test : Program 4}

def keepAddr (ctx h f : Term n) :=
  Stock.cellTerm .one (push .one h) (push (neg f) ctx) (clashAddr f h) .zero

def lastBoard (N s g : Term n) :=
  let q := Exit.start N s g
  let j := markIndex N s g
  result (board N (Exit.moves s g) (dst N s g)) (Birth.fresh N q) (Birth.mark N q)
    (Exit.page N s g) (Birth.fresh N q) j (.unary .succ j)

def lastTape (N s g : Term n) :=
  let j := markIndex N s g
  let t := Term.unary .succ j
  push (Travel.move j t j t j) (moveList (Exit.moves s g) (dst N s g))

def Synced.changeControl (old : Synced Δ test p i g s c) (e : Proof Δ (.eq c d)) :
    Synced Δ test p i g s d :=
  ⟨.conjIntro ((Proof.conjLeft old.state).eqTrans
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) e))) (.conjRight old.state),
    old.tape,old.legal⟩

def Synced.three
    (old : Synced Δ test p i g s (cutCtl f ctx l (keepAddr ctx h f) pc w xs))
    (enough : Proof Δ (Internal.lower (Birth.amount s) (.unary .succ (.unary .succ .one))))
    (negHit : Proof Δ (mem h (neg f))) (posHit : Proof Δ (mem h f))
    (pos : Proof Δ (selected ctx xs f arg))
    (row : Proof Δ (Travel.slot (tableAt p) pc l)) :
    let N := (source test).budget p
    Synced Δ test p (.unary .succ (.unary .succ (.unary .succ i)))
      (lastTape N s g) (lastBoard N s g) (resumed N s g l pc w xs arg) := by
  let N := (source test).budget p
  let x := index s g
  let j := markIndex N s g
  let den := denial j (.unary .succ j) (Exit.branch pc w) xs
  have cut := old.cut (withinPrev enough)
  have ctl := Birth.decrement N x (.numeral 2) (Birth.notLast (withinPrev enough))
  have room' : Proof Δ (room (dst N s g)) := replaceBound
    ((mapOne .leftCode ctl).eqTrans (pairFields.left _ _)).symmEq (.refl _) (Birth.predLower enough)
  have mid := Synced.keep (h := h) (ctx := push (neg f) ctx) (l := clashAddr f h)
    (pc := .binary skipLeft pc l) (w := w) (xs := push den xs) cut room'
  have sel := retain negHit (newest ctx xs (neg f) den)
  have yes := retain posHit (older den (negDifferent f) pos)
  have reserve := Birth.drawReserve (Δ := Δ) N s x .zero
  have pay : Proof Δ (Internal.lower N .one) := incBound (fitOfGap (zeroAdd _))
  have ret := Birth.positiveReturn (index (dst N s g) (Exit.moves s g)) reserve pay
    (Proof.succNotZero .zero)
  have last := mid.forward (resumeClash mid.state sel yes ret)
  exact last.changeControl (mapTwo .pairCode (branchTarget w row) (.refl _))

end TreeScan.Travel.Reindex

end TimeTravelZF.Aux.Replay.Numeric.Internal
