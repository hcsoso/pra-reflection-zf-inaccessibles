import TimeTravelZF.CertificateMP

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Scan.MP
open PRLogic Program Stopping Coding
open Aux.Replay.Numeric.Internal
variable {n : Nat}

def fstN (z : Nat) := (unpair (z-1)).1
def sndN (z : Nat) := (unpair (z-1)).2
@[simp] theorem fstNode (x y : Nat) : fstN (node x y) = x := by simp [fstN,node]
@[simp] theorem sndNode (x y : Nat) : sndN (node x y) = y := by simp [sndN,node]
@[simp] theorem fstZero : fstN 0 = 0 := (show (unpair (pair 0 0)).1 = 0 by simp)
@[simp] theorem sndZero : sndN 0 = 0 := (show (unpair (pair 0 0)).2 = 0 by simp)

theorem fields (z : Nat) (h : z ≠ 0) : z = node (fstN z) (sndN z) := by
  unfold node fstN sndN
  rw [pair_unpair]
  omega

theorem lhsValue (f : Program n) (ρ : Fin n → Nat) :
    (lhs f).eval ρ = fstN (f.eval ρ) := by rw [lhs,app₁,tailP,app₁,eval_leftCode,eval_pred]; rfl
theorem rhsValue (f : Program n) (ρ : Fin n → Nat) :
    (rhs f).eval ρ = sndN (f.eval ρ) := by rw [rhs,app₁,headP,app₁,eval_rightCode,eval_pred]; rfl

def body (l : Nat) := sndN (sndN (sndN (sndN l)))
def conclusion (w g b : Nat) := node w (node g b)
def premise (w g a b : Nat) := conclusion w g (node 3 (node a b))

theorem combineReject (a l : Nat) : combine.eval (three a l 0) = 0 := by
  rw [combine,app₃,eval_ifZero,minor,project,last₃]
  simp only [↓reduceIte]
  rfl

theorem combineValue (a l w g x : Nat) :
    combine.eval (three a l (conclusion w g x)) =
      if a = x then
        if l = premise w g a (body l) then conclusion w g (body l) else 0
      else 0 := by
  simp only [combine,app₃,eval_ifZero,gateValue,minor,major,project,first₃,second₃,last₃,
    expected,frame,resultBody,lhsValue,rhsValue,app₂,eval_nodeCode,eval_constNat,
    conclusion,premise,body,fstNode,sndNode,show node w (node g x) ≠ 0 from node_ne_nil _ _,↓reduceIte]
  rfl

theorem hit (w g a b : Nat) :
    combine.eval (three a (premise w g a b) (conclusion w g a)) = conclusion w g b := by
  rw [combineValue]
  have e : body (premise w g a b) = b := by simp [body,premise,conclusion]
  simp [e]

theorem applyTag (c : Program 2) (i x j : Nat) :
    (tagTest j).eval (arguments c (node i x)) = if i = j then 1 else 0 := by
  rw [tagTest,gateValue,app₁,project,eval_constNat,eval_constNat]
  change (if tailP.eval (Fin.cases (node i x) Fin.elim0) = j then 1 else 0) = _
  rw [leftField]

theorem branchMP (other : Program 2) (i x : Nat) (ne : i ≠ 4) (neq : i ≠ 2) :
    value (core other) (node i x) =
      if i = 3 then evaluate.eval (arguments (core other) (node i x))
      else other.eval (arguments (core other) (node i x)) := by
  rw [core,normalForm _ _ _ ne]
  simp only [neq,↓reduceIte]
  change (ifZero.apply₃ (tagTest 3) other evaluate).eval (arguments (core other) (node i x)) = _
  rw [app₃,eval_ifZero,applyTag]
  split <;> simp_all [core]

theorem lookupValue {c : Program 2} {p q : Nat} {f : Program 2}
    (h : f.eval (arguments c p) = q) (lt : q < p) :
    (lookup f).eval (arguments c p) = value c q := by
  rw [lookup,app₃,h,project,project]
  exact eval_readTable _ lt

theorem childrenValue (c : Program 2) (x : Nat) :
    children.eval (arguments c (node 3 x)) = sndN x := by
  rw [children,rhsValue,rhsValue,project,arguments,first₂,sndNode]

theorem bounds (x : Nat) :
    fstN (sndN x) < node 3 x ∧ sndN (sndN x) < node 3 x := by
  have first : sndN x ≤ x := Nat.le_trans (unpair_snd_le _) (Nat.sub_le _ _)
  have next := Nat.lt_of_le_of_lt first (right_lt_node 3 x)
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_trans (unpair_fst_le _) (Nat.sub_le _ _)) next,
    Nat.lt_of_le_of_lt (Nat.le_trans (unpair_snd_le _) (Nat.sub_le _ _)) next⟩

theorem executeValue (other : Program 2) (x : Nat) :
    value (core other) (node 3 x) =
      combine.eval (three (fstN x) (value (core other) (fstN (sndN x)))
        (value (core other) (sndN (sndN x)))) := by
  let c := core other
  let xs := arguments c (node 3 x)
  have left : (lhs children).eval xs = fstN (sndN x) := by
    rw [lhsValue,childrenValue]
  have right : (rhs children).eval xs = sndN (sndN x) := by
    rw [rhsValue,childrenValue]
  have a : (lhs (rhs (.proj 0 : Program 2))).eval xs = fstN x := by
    rw [lhsValue,rhsValue,project]
    exact congrArg fstN (sndNode _ _)
  rw [branchMP _ _ _ (by decide) (by decide)]
  simp only [↓reduceIte]
  exact (app₃ combine _ _ _ xs).trans (by
    rw [a,lookupValue left (bounds x).1,lookupValue right (bounds x).2])

end TimeTravelZF.Arithmetic.Certificate.Scan.MP