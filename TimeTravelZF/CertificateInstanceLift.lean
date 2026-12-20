import TimeTravelZF.CertificateBookInsert

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.InstanceCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)
abbrev P := Program 2
open Aux
open DenialCode (tagged taggedEq paired pairedEq tagCode pairCodeOf tagEq joinEq)
open Substitution (raised raisedSucc)
variable {m d k : Nat} {xs : List (Term n)}

def Slots (k : Nat) (xs : List (Term n)) :=
  ∀ (j : Nat) (h : j < xs.length), term xs[j] = node 0 (j+1+k)
theorem full (m : Nat) : Slots 0 (Reflection.variables m) := by
  intro j h
  simp only [Reflection.variables,List.getElem_ofFn]
  rfl
theorem drop {i : Term n} (h : Slots k (i :: xs)) : Slots (k+1) xs := by
  intro j lt
  have e := h (j+1) (Nat.succ_lt_succ lt)
  rw [List.getElem_cons_succ,Nat.add_right_comm (j+1) 1 k] at e
  exact e
theorem extend {i : Term n} (e : term i = node 0 (k+1)) (h : Slots (k+1) xs) :
    Slots k (i :: xs) := by
  intro j lt
  cases j with
  | zero => rw [List.getElem_cons_zero,e,Nat.add_comm 1 k]
  | succ j =>
    rw [List.getElem_cons_succ,h j (Nat.lt_of_succ_lt_succ lt),Nat.add_right_comm (j+1) 1 k]
    rfl

theorem binary (k f a b : Nat) :
    raised k (TI.binaryApp f a b) = TI.binaryApp f (raised k a) (raised k b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [raisedSucc,ih,raisedSucc,raisedSucc,TI.binaryApp,Shift.appValue,Shift.consValue,
      Shift.consValue,Shift.nilValue]
    rfl
theorem unary (k f a : Nat) :
    raised k (TI.unaryApp f a) = TI.unaryApp f (raised k a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [raisedSucc,ih,raisedSucc,TI.unaryApp,Shift.appValue,Shift.consValue,Shift.nilValue]
    rfl
theorem fixedZero (k : Nat) : raised k Base.Equations.literal = Base.Equations.literal := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [raisedSucc,ih]
    change Shift.T (term (Term.zero (n := 0))) 0 = _
    rw [Shift.mapTerm,Term.rename_zero]
    rfl
theorem fixedNum (k i : Nat) : raised k (Target.N i) = Target.N i := by
  induction i with
  | zero => rw [Target.startNat]; exact fixedZero k
  | succ i ih => rw [Target.stepNat,unary,ih]
theorem tag (k i x : Nat) : raised k (tagCode i x) = tagCode i (raised k x) := by
  rw [DenialCode.tagCode,binary,fixedNum]
  rfl
theorem pair (k x y : Nat) :
    raised k (pairCodeOf x y) = pairCodeOf (raised k x) (raised k y) :=
  binary k _ x y
theorem var (k j : Nat) : raised k (node 0 j) = node 0 (j+k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [raisedSucc,ih,Shift.varValue]; simp [Nat.add_assoc]

theorem slotEq (s : Slots k xs) (j : Nat) (h : j < xs.length + d) :
    raised k (DenialCode.variableCode j d) = term (Specialize.plug xs d j) := by
  unfold DenialCode.variableCode Specialize.plug
  split
  · rw [binary,fixedZero]; rfl
  · have l : j-d < xs.length := by omega
    rw [unary,var,Specialize.argument,List.getElem?_eq_getElem l]
    change _ = TI.unaryApp _ (term xs[j-d])
    rw [s]

theorem termEq (s : Slots k xs) (t : Num) (h : Aux.width t ≤ xs.length + d) :
    raised k (DenialCode.T t.code d) = term (Specialize.term xs d t) := by
  induction t with
  | var j => simp only [Signed.Term.code,DenialCode.termNode,↓reduceIte]; exact slotEq s j h
  | zero =>
    simp only [Signed.Term.code,DenialCode.termNode,reduceCtorEq,↓reduceIte,tag,fixedZero]
    exact DenialCode.tagEq 1 (Term.zero (n := n))
  | succ a ih =>
    simp only [Signed.Term.code,DenialCode.termNode,reduceCtorEq,show (2:Nat) ≠ 1 by decide,↓reduceIte,tag,ih h]
    exact DenialCode.tagEq 2 _
  | add a b l r =>
    rw [Aux.width] at h
    simp only [Signed.Term.code,DenialCode.termNode,reduceCtorEq,show (3:Nat) ≠ 1 by decide,show (3:Nat) ≠ 2 by decide,↓reduceIte,tag,pair,unpair_pair,
      l (Nat.le_trans (Nat.le_max_left _ _) h),r (Nat.le_trans (Nat.le_max_right _ _) h)]
    exact joinEq 3 _ _
  | mul a b l r =>
    rw [Aux.width] at h
    simp only [Signed.Term.code,DenialCode.termNode,reduceCtorEq,show (4:Nat) ≠ 1 by decide,show (4:Nat) ≠ 2 by decide,show (4:Nat) ≠ 3 by decide,↓reduceIte,tag,pair,unpair_pair,
      l (Nat.le_trans (Nat.le_max_left _ _) h),r (Nat.le_trans (Nat.le_max_right _ _) h)]
    exact joinEq 4 _ _

end TimeTravelZF.Arithmetic.Certificate.InstanceCode