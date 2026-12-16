import TimeTravelZF.TotalSend

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Env
open Script.Scan
variable {x y i t d : Term n}

def tripTape (y t width : Term n) :=
  let payload := Term.binary .pairCode y (.binary .pairCode t
    (.binary .pairCode y (.binary .pairCode t (.unary .pred width))))
  push (push .one payload) .zero

def resume (s y t w deps arg : Term n) :=
  let width := Term.binary markWidth s t
  Term.binary .pairCode (tripTape y t width)
    (.binary .pairCode w (push (.binary sendCode arg width) deps))

def returnEq (s y t w deps arg : Term n) :
    Proof Δ (.eq (.ternary callCode s (frozen 6 y t (.binary .pairCode w deps)) arg)
      (resume s y t w deps arg)) := by
  let denial := frozen 6 y t (.binary .pairCode w deps)
  let xs := input s denial arg
  have state : Proof Δ (.eq (.app (.proj 0) xs) s) := .equation (.proj 0 xs)
  have h : Proof Δ (.eq (.app (.proj 1) xs) denial) := .equation (.proj 1 xs)
  have a : Proof Δ (.eq (.app (.proj 2) xs) arg) := .equation (.proj 2 xs)
  have p := (moreEq h).eqTrans (tailEq _ _)
  have first := (unaryComp .leftCode _ xs p).eqTrans (pairFields.left _ _)
  have rest := (unaryComp .rightCode _ xs p).eqTrans (pairFields.right _ _)
  have last := (unaryComp .leftCode _ xs rest).eqTrans (pairFields.left _ _)
  have data := (unaryComp .rightCode _ xs rest).eqTrans (pairFields.right _ _)
  have frame := (unaryComp .leftCode _ xs data).eqTrans (pairFields.left _ _)
  have old := (unaryComp .rightCode _ xs data).eqTrans (pairFields.right _ _)
  have width := binaryComp markWidth _ _ xs state last
  have tail := binaryComp .pairCode _ _ xs last (unaryComp .pred _ xs width)
  have payload := binaryComp .pairCode _ _ xs first (binaryComp .pairCode _ _ xs last
    (binaryComp .pairCode _ _ xs first tail))
  have tape := binaryComp .nodeCode _ _ xs (binaryComp .nodeCode _ _ xs
    (numeralEquation xs 1) payload) (numeralEquation xs 0)
  exact binaryComp .pairCode _ _ xs tape (binaryComp .pairCode _ _ xs frame
    (binaryComp .nodeCode _ _ xs (binaryComp sendCode _ _ xs a width) old))

/-- The old payload stays frozen. The return reads the width at
the transported marker, even if the saved frame has no bindings. -/
def shiftedReturn (s y t w deps arg k : Term n) :
    Proof Δ (.eq (.ternary callCode s
      (.binary sendCode (frozen 6 y t (.binary .pairCode w deps)) k) arg)
      (resume s (.binary .add k y) (.binary .add k t) w deps arg)) :=
  (mapThree callCode (.refl _) (sendSaved y t w deps k) (.refl _)).eqTrans
    (returnEq _ _ _ _ _ _)

end TreeScan.Env

end TimeTravelZF.Aux.Replay.Numeric.Internal
