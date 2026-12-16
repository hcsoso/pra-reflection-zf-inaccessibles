import TimeTravelZF.KeepSearch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Reindex
open Script.Scan Anchor Lowering Exit
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f : Term n}

def control (op : Nat) (d ctx l pc w xs : Term n) := ctl .one op d ctx l .zero pc w xs
def child (l pc w xs : Term n) := pair (push l pc) (pair w xs)

def tag (op : Nat) (d ctx l pc w xs : Term n) :
    Proof Δ (.eq (.unary opcode (control op d ctx l pc w xs)) (.numeral op)) :=
  (project .one op d ctx l .zero pc w xs).tag

def header (op : Nat) (d ctx l pc w xs : Term n) :
    Proof Δ (.eq (.unary (nodeCode.apply₂ childP (bodyP leftCode)) (control op d ctx l pc w xs))
      (push l pc)) := by
  let c := control op d ctx l pc w xs
  have e : Proof Δ (.eq (.app .leftCode (env c))
      (push (Stock.cellTerm .one (push (.numeral op) d) ctx l .zero) pc)) := pairFields.left _ _
  exact binaryComp .nodeCode childP _ (env c) (project .one op d ctx l .zero pc w xs).child
    ((moreEq e).eqTrans (tailEq _ _))

def keep (h ctx l pc w xs : Term n) :
    Proof Δ (.eq (.unary structuralControl (control 1 h ctx l pc w xs))
      (child l pc w (subset ctx h xs))) := by
  let ys := env (control 1 h ctx l pc w xs)
  have e := project (Δ := Δ) .one 1 h ctx l .zero pc w xs
  have select := ternaryComp selectSlots ctxP operand slotsP ys e.ctxEq e.data e.slots
  exact binaryComp .pairCode _ _ ys (header _ _ _ _ _ _ _)
    (takeLt 1 _ (p := opcode) (xs := ys) e.tag
      (binaryComp .pairCode frameP _ ys e.frameEq select))

def openCode (k : Nat) := bodyP (query (fixed k operand))

def openPair {op k t : Nat} (e : Exit.Fields Δ c op d ctx l w xs)
    (src : Proof Δ (selected ctx xs (push (.numeral k) d) (push (.numeral t) (pair a b)))) :
    Proof Δ (.eq (.app (openCode k) (env c)) (pair a b)) := by
  have read := (e.read (tagged k (q := operand) (c := c) e.data)).eqTrans (getEq src)
  exact (moreEq read).eqTrans (tailEq _ _)

def unpack (l pc w : Term n)
    (src : Proof Δ (selected ctx xs (push (.numeral 9) d) (push (.numeral 2) (pair a b)))) :
    Proof Δ (.eq (.unary structuralControl (control 3 d ctx l pc w xs))
      (child l pc w (push a (push b xs)))) := by
  let ys := env (control 3 d ctx l pc w xs)
  have e := project (Δ := Δ) .one 3 d ctx l .zero pc w xs
  have op : Proof Δ (.eq (.app opcode ys) (.numeral 3)) := e.tag
  have read := openPair e src
  have left := (unaryComp .leftCode _ ys read).eqTrans (pairFields.left _ _)
  have right := (unaryComp .rightCode _ ys read).eqTrans (pairFields.right _ _)
  have data := binaryComp .nodeCode _ _ ys left (binaryComp .nodeCode _ slotsP ys right e.slots)
  exact binaryComp .pairCode _ _ ys (header _ _ _ _ _ _ _)
    (skipLt 2 1 _ op (takeLt 3 _ op (binaryComp .pairCode frameP _ ys e.frameEq data)))

end TreeScan.Travel.Reindex

end TimeTravelZF.Aux.Replay.Numeric.Internal
