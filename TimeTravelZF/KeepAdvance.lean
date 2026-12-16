import TimeTravelZF.KeepEmission

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Reindex
open Script.Scan Anchor Lowering Exit
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f : Term n}

def moveList (g s : Term n) := push (Birth.action (index s g) .one) g
def board (N g s : Term n) := Birth.output N s (index s g) .one
def room (s : Term n) := Internal.lower (Birth.amount s) (.unary .succ .one)

def spend (N g : Term n) (enough : Proof Δ (room s))
    (h : Proof Δ (Internal.lower (Birth.amount s) (.unary .succ k))) :
    Proof Δ (Internal.lower (Birth.amount (board N g s)) k) := by
  have e := Birth.decrement N (index s g) .one (Birth.notLast enough)
  exact replaceBound ((mapOne .leftCode e).eqTrans (pairFields.left _ _)).symmEq
    (.refl _) (Birth.predLower h)

def clear (N g : Term n) (enough : Proof Δ (room s))
    (h : Proof Δ (.eq (Birth.pin s) .zero)) :
    Proof Δ (.eq (Birth.pin (board N g s)) .zero) := by
  have e := Birth.decrement N (index s g) .one (Birth.notLast enough)
  exact (mapOne .rightCode e).eqTrans ((pairFields.right _ _).eqTrans h)

def padding {op : Nat} (which : op = 1 ∨ op = 3 ∨ op = 6 ∨ op = 8)
    (state : Proof Δ (onTape N p i g s (control op d ctx l pc w xs)))
    (enough : Proof Δ (room s))
    (eq : Proof Δ (.eq (.unary structuralControl (control op d ctx l pc w xs)) c)) :
    Proof Δ (onTape N p (.unary .succ i) (moveList g s) (board N g s) c) := by
  have code := tag (Δ := Δ) op d ctx l pc w xs
  have out := Anchor.structuralStep (tableAt p) (Proof.conjLeft (Proof.conjRight state)) enough which code
  have e := (Proof.conjLeft out).eqTrans (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (.refl _) eq))
  exact progress state (by omega) (liveControl _ _ _ _ _ _ _ _ _) code
    (.conjIntro e (.conjRight out))

def keepStep (state : Proof Δ (onTape N p i g s (control 1 h ctx l pc w xs)))
    (enough : Proof Δ (room s)) :
    Proof Δ (onTape N p (.unary .succ i) (moveList g s) (board N g s)
      (child l pc w (subset ctx h xs))) :=
  padding (by decide) state enough (keep _ _ _ _ _ _)

def unpackStep (state : Proof Δ (onTape N p i g s (control 3 d ctx l pc w xs)))
    (enough : Proof Δ (room s))
    (src : Proof Δ (selected ctx xs (push (.numeral 9) d) (push (.numeral 2) (pair a b)))) :
    Proof Δ (onTape N p (.unary .succ i) (moveList g s) (board N g s)
      (child l pc w (push a (push b xs)))) :=
  padding (by decide) state enough (unpack _ _ _ src)

def objectStep (state : Proof Δ (onTape N p i g s (control 6 d ctx l pc w xs)))
    (enough : Proof Δ (room s))
    (src : Proof Δ (selected ctx xs (push (.numeral 10) d) (push (.numeral 3) (pair a b)))) :
    Proof Δ (onTape N p (.unary .succ i) (moveList g s) (board N g s)
      (child l pc (Env.extended false w a) (push b xs))) :=
  padding (by decide) state enough (object _ _ _ src)

def numberStep (state : Proof Δ (onTape N p i g s (control 8 d ctx l pc w xs)))
    (enough : Proof Δ (room s))
    (src : Proof Δ (selected ctx xs (push (.numeral 11) d) (push (.numeral 4) (pair a b)))) :
    Proof Δ (onTape N p (.unary .succ i) (moveList g s) (board N g s)
      (child l pc (Env.extended true w a) (push b xs))) :=
  padding (by decide) state enough (number _ _ _ src)

end TreeScan.Travel.Reindex

end TimeTravelZF.Aux.Replay.Numeric.Internal
