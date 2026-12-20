import TimeTravelZF.CertificateMPSound

/-! The remaining universal rule has a nonempty context. Its certificate
stores the parent context. Compare the child's entire context with the
parent lifted through the new binder. -/
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Scan
open PRLogic Program Stopping Coding MP
open Aux.Replay.Numeric.Internal

structure Rules where
  base : Program 1
  induction : Program 1
  scope : Program 3

namespace Rules
variable (R : Rules)

def parent : Program 2 := .proj 0
def subproof : Program 2 := .proj 1
def width := pred.apply₁ (lhs subproof)
def lifted := lhs (rhs subproof)
def bindResult := nodeCode.apply₂ width (nodeCode.apply₂ parent
  (nodeCode.apply₂ (constNat 2 4) (rhs (rhs subproof))))
def general := ifZero.apply₃ (lhs subproof) (.zero 2)
  (gate (R.scope.apply₃ width parent lifted) (constNat 2 1) bindResult)

def payload := rhs (.proj 0 : Program 2)
def runGeneral := R.general.apply₂ (lhs payload) (lookup (rhs payload))
def choose (j : Nat) (yes no : Program 2) := ifZero.apply₃ (tagTest j) no yes
def leaves := choose 0 (R.base.apply₁ payload)
  (choose 1 (R.induction.apply₁ payload) (choose 5 R.runGeneral (.zero 2)))
def last := ifZero.apply₃ (.proj 0) (.zero 2) R.leaves
def scanner := core R.last
def verify := check R.scanner

theorem generalZero (g : Nat) : R.general.eval (two g 0) = 0 := by
  rw [general,app₃,eval_ifZero,lhsValue,subproof,project,last₂,fstZero]
  simp only [↓reduceIte]
  rfl

theorem generalValue (w g h b : Nat) :
    R.general.eval (two g (conclusion w h b)) =
      if w = 0 then 0 else
        if R.scope.eval (three (w-1) g h) = 1 then conclusion (w-1) g (node 4 b) else 0 := by
  simp only [general,app₃,eval_ifZero,gateValue,width,lifted,parent,subproof,bindResult,
    app₂,app₁,eval_nodeCode,eval_pred,eval_constNat,lhsValue,rhsValue,project,first₂,last₂,
    conclusion,fstNode,sndNode]
  rfl

theorem chooseValue (c : Program 2) (i x j : Nat) (yes no : Program 2) :
    (choose j yes no).eval (arguments c (node i x)) =
      if i = j then yes.eval (arguments c (node i x)) else no.eval (arguments c (node i x)) := by
  rw [choose,app₃,eval_ifZero,applyTag]
  split <;> simp_all

theorem payloadValue (c : Program 2) (i x : Nat) :
    payload.eval (arguments c (node i x)) = x := by
  rw [payload,rhsValue,project,arguments,first₂,sndNode]

theorem generalRead (x : Nat) :
    R.runGeneral.eval (arguments R.scanner (node 5 x)) =
      R.general.eval (two (fstN x) (value R.scanner (sndN x))) := by
  have lt : sndN x < node 5 x := Nat.lt_of_le_of_lt
    (Nat.le_trans (unpair_snd_le _) (Nat.sub_le _ _)) (right_lt_node _ _)
  rw [runGeneral,app₂,lhsValue,payloadValue]
  rw [lookupValue (q := sndN x) _ lt]
  rw [rhsValue,payloadValue]

theorem rest (i x : Nat) (h₄ : i ≠ 4) (h₂ : i ≠ 2) (h₃ : i ≠ 3) :
    value R.scanner (node i x) =
      if i = 0 then R.base.eval (Fin.cases x Fin.elim0)
      else if i = 1 then R.induction.eval (Fin.cases x Fin.elim0)
      else if i = 5 then R.runGeneral.eval (arguments R.scanner (node i x)) else 0 := by
  unfold scanner
  rw [branchMP _ _ _ h₄ h₂]
  simp only [h₃,↓reduceIte]
  let xs := arguments R.scanner (node i x)
  have ne : xs 0 ≠ 0 := node_ne_nil _ _
  have p : R.last.eval xs = R.leaves.eval xs := by
    rw [last,app₃,eval_ifZero,project]
    simp only [ne,↓reduceIte]
  refine p.trans ?_
  unfold xs
  rw [leaves,chooseValue,chooseValue,chooseValue,app₁,app₁,payloadValue]
  rfl

theorem skipZero (xs : Fin 2 → Nat) (z : xs 0 = 0) : (step R.scanner).eval xs = 0 := by
  have skip (i : Nat) (ne : 0 ≠ i) : (tagTest i).eval xs = 0 := by
    rw [tagTest,gateValue,app₁,project,z,tailP,app₁,eval_leftCode,eval_pred,eval_constNat]
    change (if fstN 0 = i then _ else 0) = 0
    simp only [fstZero,ne,↓reduceIte]
  have bypass (i : Nat) (ne : 0 ≠ i) (a b : Program 2) :
      (ifZero.apply₃ (tagTest i) a b).eval xs = a.eval xs := by
    rw [app₃,eval_ifZero,skip i ne]
    simp only [↓reduceIte]
  change (ifZero.apply₃ (tagTest 4) R.scanner (promotion.apply₁ child)).eval xs = _
  rw [bypass 4 (by decide)]
  change (ifZero.apply₃ (tagTest 2) (dispatch R.last) (discharge.apply₁ child)).eval xs = _
  rw [bypass 2 (by decide),dispatch,bypass 3 (by decide),last,app₃,eval_ifZero,project,z]
  simp only [↓reduceIte]
  rfl

theorem startZero : value R.scanner 0 = 0 :=
  (eval_course _ _).trans (R.skipZero _ rfl)

end Rules
end TimeTravelZF.Arithmetic.Certificate.Scan