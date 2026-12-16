import TimeTravelZF.FormulaCases

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

def atomWidth (x y : Term n) := Term.unary .succ (.unary .succ (larger x y))

def atomArity (j : Nat) (lt : j < 2) (x y : Term n) :
    Proof Δ (.eq (arity (joinCode j x y)) (atomWidth x y)) := by
  let a := joinCode j x y
  let xs := formulaArgs a
  have tag := (syntaxTag (Δ := Δ) a).eqTrans (headEq (.numeral j) (.binary .pairCode x y))
  have body := (syntaxBody (Δ := Δ) a).eqTrans (tailEq (.numeral j) (.binary .pairCode x y))
  have branch := selected 5 formulaBranches firstField xs (j := j) (by omega) tag
  have openA := (arityOpen (Δ := Δ) a).eqTrans ((passLive (nodeLive _ _)).eqTrans branch)
  have l := (unaryComp .leftCode _ xs body).eqTrans (pairFields.left x y)
  have r := (unaryComp .rightCode _ xs body).eqTrans (pairFields.right x y)
  have choice := ternaryComp .ifZero _ _ _ xs (binaryComp .sub _ _ xs r l) l r
  have atom := unaryComp .succ _ xs (unaryComp .succ _ xs choice)
  have branchEq : formulaBranches j = formulaBranches 0 := by
    match j with
    | 0 | 1 => rfl
    | j+2 => omega
  rw [branchEq] at openA
  exact openA.eqTrans atom

def liftAtomScope (j : Nat) (lt : j < 2) (x y r k d : Term n)
    (h : Proof Δ (fitsAt d (joinCode j x y))) :
    Proof Δ (fitsAt (.unary .succ d) (Rename.entry liftIndex (joinCode j x y) r k)) := by
  let u := Rename.act liftIndex k r x
  let v := Rename.act liftIndex k r y
  have old := slotBound (d := d) (x := atomWidth x y)
    (liveEq (scopeOpen d _ _ (atomArity j lt x y)) h)
  have m := maxBounds (Δ := Δ) x y
  have a := extendBound (incBound (Proof.conjLeft m)) (Rename.shiftBound k r x)
  have b := extendBound (incBound (Proof.conjRight m)) (Rename.shiftBound k r y)
  have bound := extendBound (incBound old) (incBound (incBound (capMax a b)))
  have eq := (mapOne ArityProgram.setArity (Rename.atAtom (Δ := Δ) liftIndex j lt x y r k)).eqTrans
    (atomArity j lt u v)
  exact liveEq (scopeOpen (.unary .succ d) _ _ eq).symmEq (scopedBy (.succNotZero _) bound)

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
