import TimeTravelZF.CertificateWitness

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Base
open PRLogic Program Stopping Coding Scan.MP PRA
variable {n : Nat}

def qStep : P :=
  ifLt (lhs current) (constNat 2 2) yes (ifLt (lhs current) (constNat 2 4)
    (both (fetch (first current)) (fetch (second current))) (.zero 2))
def qTest := course qStep
def Q (x : Nat) := out qStep x

theorem qValue (i x : Nat) : Q (node i x) =
    if i < 2 then 1 else if i < 4 then
      (if Q (fstN x) = 1 then Q (sndN x) else 0) else 0 := by
  let p := node i x
  let r := env qStep p
  have e : current.eval r = p := rfl
  have firstEq : (first current).eval r = fstN x := by rw [first,lhsValue,rhsValue,e]; rw [sndNode]
  have secondEq : (second current).eval r = sndN x := by rw [second,rhsValue,rhsValue,e]; rw [sndNode]
  have read (a : P) (y : Nat) (h : a.eval r = y) (lt : y < p) :
      (fetch a).eval r = Q y := by
    rw [fetch,app₃,h,e,project]
    exact eval_readTable qStep lt
  have l := read _ _ firstEq (Nat.lt_of_le_of_lt (Nat.le_trans (unpair_fst_le _) (Nat.sub_le _ _))
    (right_lt_node _ _))
  have u := read _ _ secondEq (Nat.lt_of_le_of_lt (Nat.le_trans (unpair_snd_le _) (Nat.sub_le _ _))
    (right_lt_node _ _))
  change (ifLt (lhs current) (constNat 2 2) yes (ifLt (lhs current) (constNat 2 4)
    (both (fetch (first current)) (fetch (second current))) (.zero 2))).eval r = _
  rw [eval_ifLt,eval_ifLt,both,Scan.gateValue,l,u,lhsValue,e,yes,eval_constNat,
    eval_constNat,eval_constNat,Symbol.zeroEval]
  unfold p
  rw [fstNode]

theorem qIff (A : Formula n) : Q (formula A) = 1 ↔ QuantifierFree A := by
  induction A with
  | falsum => exact iff_of_true (by rw [formula,qValue]; rfl) .falsum
  | eq x y => exact iff_of_true (by rw [formula,qValue]; rfl) (.eq x y)
  | all A _ | ex A _ =>
    exact iff_of_false (by rw [formula,qValue]; exact Nat.zero_ne_one) (by intro h; cases h)
  | imp A B l r | conj A B l r =>
    rw [formula,qValue,fstNode,sndNode]
    change (if Q (formula A) = 1 then Q (formula B) else 0) = 1 ↔ _
    constructor
    · intro h
      split at h
      next v => constructor <;> first | exact l.mp v | exact r.mp h
      next => contradiction
    · intro h
      cases h
      rename_i u v
      rw [l.mpr u,r.mpr v]; rfl

end TimeTravelZF.Arithmetic.Certificate.Base