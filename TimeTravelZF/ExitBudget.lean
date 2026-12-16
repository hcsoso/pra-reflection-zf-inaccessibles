import TimeTravelZF.ExitBranch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Exit
open Script.Scan Anchor Lowering
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg : Term n}

def projectCtl (ds graph ctl : Program 3) (ys : Fin 3 → Term n)
    (e : Proof Δ (.eq (.app ctl ys) b)) :
    Proof Δ (.eq (snd (snd (.app (pairCode.apply₂ ds (pairCode.apply₂ graph ctl)) ys))) b) := by
  have mid := binaryComp .pairCode graph ctl ys (.refl _) e
  have rest := (mapOne .rightCode (binaryComp .pairCode ds _ ys (.refl _) mid)).eqTrans
    (pairFields.right _ _)
  exact (mapOne .rightCode rest).eqTrans (pairFields.right _ _)

def restoredControls (s a d u v j z : Term n) :
    Proof Δ (.eq (Birth.controls (result s a d u v j z)) (snd (snd u))) := by
  let ys := input u (snd s) (fields a d v j z)
  have page : Proof Δ (.eq (.app (.proj 0) ys) u) := .equation (.proj 0 ys)
  have board : Proof Δ (.eq (snd (result s a d u v j z))
      (.ternary Trip.pasteBoard u (snd s) (fields a d v j z))) := pairFields.right _ _
  exact (mapOne .rightCode (mapOne .rightCode board)).eqTrans
    (projectCtl _ _ _ ys (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys page)))

def page (N s g : Term n) := snd (Birth.roof N (start N s g))

def cutPage (N g : Term n) (room : Proof Δ (Internal.lower (Birth.amount s) (.unary .succ .one))) :
    Proof Δ (.eq (snd (snd (page N s g))) (pair (.unary .pred (Birth.amount s)) (Birth.pin s))) := by
  let x := index s g
  let m := Birth.mid N s x (.numeral 2)
  have first := Birth.controlsBirth (Δ := Δ) N (start N s g) .zero
  have both := (Birth.controlsBirth (Δ := Δ) N (Birth.roof N (start N s g)) .zero).eqTrans first
  have out := (Birth.controlsMap (Birth.finish (Δ := Δ) N m .zero)).eqTrans both
  exact first.eqTrans (out.symmEq.eqTrans (Birth.decrement N x (.numeral 2) (Birth.notLast room)))

def resumeBudget {old : Term n} (a d v j z g : Term n)
    (room : Proof Δ (Internal.lower (Birth.amount old) (.unary .succ .one)))
    (bound : Proof Δ (Internal.lower (Birth.amount old) (.unary .succ k))) :
    Proof Δ (Internal.lower (Birth.amount (result s a d (page N old g) v j z)) k) := by
  have e := (restoredControls (Δ := Δ) s a d (page N old g) v j z).eqTrans (cutPage N g room)
  exact replaceBound ((mapOne .leftCode e).eqTrans (pairFields.left _ _)).symmEq
    (.refl _) (Birth.predLower bound)

end TreeScan.Travel.Exit

end TimeTravelZF.Aux.Replay.Numeric.Internal
