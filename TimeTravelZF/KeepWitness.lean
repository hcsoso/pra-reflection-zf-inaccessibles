import TimeTravelZF.KeepControl

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Reindex
open Script.Scan Anchor Lowering Exit
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f : Term n}

def witnessOutput (num : Bool) (k : Nat) :=
  let v := openCode k
  pairCode.apply₂ ((extendFrame num).apply₂ frameP (leftCode.apply₁ v))
    (nodeCode.apply₂ (rightCode.apply₁ v) slotsP)

def extract {op q t : Nat} (num : Bool) (e : Exit.Fields Δ c op d ctx l w xs)
    (src : Proof Δ (selected ctx xs (push (.numeral q) d) (push (.numeral t) (pair a b)))) :
    Proof Δ (.eq (.app (witnessOutput num q) (env c)) (pair (Env.extended num w a) (push b xs))) := by
  have data := openPair e src
  have left := (unaryComp .leftCode _ (env c) data).eqTrans (pairFields.left _ _)
  have right := (unaryComp .rightCode _ (env c) data).eqTrans (pairFields.right _ _)
  exact binaryComp .pairCode _ _ (env c)
    (binaryComp (extendFrame num) frameP _ (env c) e.frameEq left)
    (binaryComp .nodeCode _ slotsP (env c) right e.slots)

def object (l pc w : Term n)
    (src : Proof Δ (selected ctx xs (push (.numeral 10) d) (push (.numeral 3) (pair a b)))) :
    Proof Δ (.eq (.unary structuralControl (control 6 d ctx l pc w xs))
      (child l pc (Env.extended false w a) (push b xs))) := by
  let ys := env (control 6 d ctx l pc w xs)
  have e := project (Δ := Δ) .one 6 d ctx l .zero pc w xs
  have op : Proof Δ (.eq (.app opcode ys) (.numeral 6)) := e.tag
  exact binaryComp .pairCode _ _ ys (header _ _ _ _ _ _ _)
    (skipLt 2 4 _ op (skipLt 4 2 _ op (takeLt 6 _ op (extract false e src))))

def number (l pc w : Term n)
    (src : Proof Δ (selected ctx xs (push (.numeral 11) d) (push (.numeral 4) (pair a b)))) :
    Proof Δ (.eq (.unary structuralControl (control 8 d ctx l pc w xs))
      (child l pc (Env.extended true w a) (push b xs))) := by
  let ys := env (control 8 d ctx l pc w xs)
  have e := project (Δ := Δ) .one 8 d ctx l .zero pc w xs
  have op : Proof Δ (.eq (.app opcode ys) (.numeral 8)) := e.tag
  exact binaryComp .pairCode _ _ ys (header _ _ _ _ _ _ _)
    (skipLt 2 6 _ op (skipLt 4 4 _ op (skipLt 7 1 _ op (extract true e src))))

end TreeScan.Travel.Reindex

end TimeTravelZF.Aux.Replay.Numeric.Internal
