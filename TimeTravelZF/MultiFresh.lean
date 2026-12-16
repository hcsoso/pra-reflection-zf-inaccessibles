import TimeTravelZF.MultiSend

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Multi
open Script.Scan Anchor Lowering Exit Reindex
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

def entry (ctx u l pc w xs : Term n) :=
  pair (push (Fresh.tree ctx u l) pc) (pair w xs)
def idx (N s g : Term n) := markIndex N s g
def off (N s g : Term n) := Term.unary .succ (idx N s g)
def origin (N s g : Term n) := Birth.count (Exit.dst N s g)
def obj (N s g : Term n) := plus (off N s g) (plus (origin N s g) (.numeral 6))
def valueAt (N s g : Term n) := bankValue (origin N s g) (off N s g)
def outputList (N s g : Term n) := bankMoves (Exit.dst N s g) (Exit.moves s g)
def sent (N s g : Term n) :=
  push (Travel.move (idx N s g) (off N s g) (idx N s g) (off N s g) (idx N s g)) (outputList N s g)
def restoredBoard (N s g : Term n) :=
  let q := Exit.start N s g
  let b := Birth.fresh N q
  result (bankBoard N (Exit.dst N s g) (Exit.moves s g)) b (Birth.mark N q) (Exit.page N s g)
    b (idx N s g) (off N s g)

def witnessCtl (N s g ctx u l pc w xs : Term n) :=
  child (Fresh.witness ctx u l) (.unary .succ pc) (Exit.branch pc w)
    (push (tagTerm 3 (pair (obj N s g) (valueAt N s g))) xs)

variable {test : Program 4}

def freshReturn (old : Synced Δ test p i g s (entry ctx u l pc w xs))
    (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 4)))
    (lookup : Proof Δ (Travel.slot (tableAt p) pc (Fresh.witness ctx u l))) :
    let N := (source test).budget p
    Synced Δ test p (.unary .succ (.unary .succ i)) (sent N s g) (restoredBoard N s g)
      (witnessCtl N s g ctx u l pc w xs) := by
  let N := (source test).budget p
  let x := index s g
  have ok := withinPrev (withinPrev room)
  have cut := Reindex.Synced.cut (f := Fresh.banks) (ctx := ctx) (l := Fresh.witness ctx u l)
    (r := Fresh.leaf ctx) (pc := pc) (w := w) (xs := xs) old ok
  have ctl := Birth.decrement N x (.numeral 2) (Birth.notLast ok)
  have room' := replaceBound ((mapOne .leftCode ctl).eqTrans (pairFields.left _ _)).symmEq
    (.refl _) (Birth.predLower room)
  have pay : Proof Δ (Internal.lower N .one) := incBound (fitOfGap (zeroAdd _))
  have saved := Birth.drawReserve (Δ := Δ) N s x .zero
  let den := denial (idx N s g) (off N s g) (Exit.branch pc w) xs
  have sel := newest (Δ := Δ) ctx xs (neg Fresh.banks) den
  have back := bankStep (ctx := push (neg Fresh.banks) ctx) (xs := push den xs)
    (pc := .binary skipLeft pc (Fresh.witness ctx u l)) (w := w)
    (frame := Exit.branch pc w) (deps := xs) cut room' sel saved pay
  have data := mapTwo .pairCode (.refl (Exit.branch pc w))
    (mapTwo .nodeCode (sendBank (Δ := Δ) (origin N s g) (off N s g)) (.refl xs))
  exact back.changeControl (mapTwo .pairCode (branchTarget w lookup) data)

end TreeScan.Travel.Multi

end TimeTravelZF.Aux.Replay.Numeric.Internal
