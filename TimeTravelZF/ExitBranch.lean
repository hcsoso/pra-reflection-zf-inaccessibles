import TimeTravelZF.ExitChoice

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Exit
open Script.Scan Anchor Lowering
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg : Term n}

def rightControl (N s g l r pc w xs : Term n) :=
  pair (push r (.binary skipLeft pc l)) (pair w (saved N s g (branch pc w) xs))

def cutCtl (f ctx l r pc w xs : Term n) := ctl (.numeral 3) 2 f ctx l r pc w xs

def rightEq (N s g f ctx l r pc w xs : Term n) :
    Proof Δ (.eq (.binary cutControl s (cutCtl f ctx l r pc w xs))
      (rightControl N s g l r pc w xs)) := by
  let c := cutCtl f ctx l r pc w xs
  let ys : Fin 2 → Term n := Fin.cases s (Fin.cases c Fin.elim0)
  have state : Proof Δ (.eq (.app (.proj 0) ys) s) := .equation (.proj 0 ys)
  have inputEq : Proof Δ (.eq (.app (.proj 1) ys) c) := .equation (.proj 1 ys)
  have head := (unaryComp .leftCode _ ys inputEq).eqTrans (pairFields.left _ _)
  have rest := (unaryComp .rightCode _ ys inputEq).eqTrans (pairFields.right _ _)
  have cell := (firstEq head).eqTrans (headEq _ _)
  have children := (moreEq cell).eqTrans (tailEq _ _)
  have left := (unaryComp .leftCode _ ys children).eqTrans (pairFields.left _ _)
  have right := (unaryComp .rightCode _ ys children).eqTrans (pairFields.right _ _)
  have counter := (moreEq head).eqTrans (tailEq _ _)
  have frm := (unaryComp .leftCode _ ys rest).eqTrans (pairFields.left _ _)
  have old := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  have store := (ternaryComp saveChoice _ _ _ ys state
    (binaryComp branchCode _ _ ys counter frm) old).eqTrans (saveEq N s g _ _)
  exact binaryComp .pairCode _ _ ys
    (binaryComp .nodeCode _ _ ys right (binaryComp skipLeft _ _ ys counter left))
    (binaryComp .pairCode _ _ ys frm store)

def moves (s g : Term n) := push (Birth.action (index s g) (.numeral 2)) g
def dst (N s g : Term n) := Birth.output N s (index s g) (.numeral 2)
def advance (N p z : Term n) := Term.ternary (Numeric.advance logicalCode) N p z

def enter (p f ctx l r pc w xs : Term n) (ok : Proof Δ (valid N g s))
    (room : Proof Δ (Internal.lower (Birth.amount s) (.unary .succ .one))) :
    Proof Δ (.conj (.eq (advance N p (Anchor.packed g s (cutCtl f ctx l r pc w xs)))
      (Anchor.packed (moves s g) (dst N s g) (rightControl N s g l r pc w xs)))
      (valid N (moves s g) (dst N s g))) := by
  have e := Anchor.cutStep p ok room (project (.numeral 3) 2 f ctx l r pc w xs).tag
  exact .conjIntro ((Proof.conjLeft e).eqTrans (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (.refl _) (rightEq _ _ _ _ _ _ _ _ _ _)))) (.conjRight e)

end TreeScan.Travel.Exit

end TimeTravelZF.Aux.Replay.Numeric.Internal
