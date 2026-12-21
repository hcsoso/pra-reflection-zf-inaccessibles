import TimeTravelZF.CertificatePackedFacts

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.PathFold.Packed.Rename
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots substCons substNum substArgs substExpr replace substExtend)
open Parameter (Slot recursion)
open ClaimCode.Path.ArithmeticRead (direct)
variable {n m j d : Nat} (ρ : Fin n → Term d)
set_option maxHeartbeats 2000000


def slot (s : Slot n) : Slot d where
  arity := s.arity
  symbols i := (s.symbols i).subst ρ
  unarySymbols i := (s.unarySymbols i).subst ρ

mutual
  theorem subCode {m : Nat} (s : Slot n) (f : Program m) :
      (s.code f).subst ρ = (slot ρ s).code f := by
    match f with
    | .zero _ | .succ | .proj _ => exact substNum ρ _
    | @Program.comp q l f xs =>
      rw [Slot.code,Slot.code]
      by_cases h : s.marked l q
      · rw [ite_eq_left h,ite_eq_left (show (slot ρ s).marked l q from h)]
        rfl
      · rw [ite_eq_right h,ite_eq_right (show ¬(slot ρ s).marked l q from h)]
        simp only [Fuel.compose,substCons,substNum,subCode s f,subMany s xs]
    | .recNat f g =>
      rw [Slot.code,Slot.code,Slot.recOutput,Slot.recOutput]
      change (match Slot.recTag s.arity f with
        | none => recursion (s.code f) (s.code g)
        | some i => RootCode.gate (s.unarySymbols i)).subst ρ =
          match Slot.recTag s.arity f with
          | none => recursion ((slot ρ s).code f) ((slot ρ s).code g)
          | some i => RootCode.gate ((slot ρ s).unarySymbols i)
      cases Slot.recTag s.arity f with
      | none => simp only [recursion,substCons,substNum,subCode s f,subCode s g]
      | some i =>
        simp only [RootCode.gate,RootCode.guardTerm,Term.subst_ternary,Term.subst_binary,
          Term.subst_one,substNum]
        rfl

  theorem subMany {m j : Nat} (s : Slot n) (v : Arguments m j) :
      (s.many v).subst ρ = (slot ρ s).many v := by
    match v with
    | .nil => exact Term.subst_zero ρ
    | .cons f fs => rw [Slot.many,Slot.many,substCons,subCode,subMany]
end

theorem subExpr (s : Slot n) (v : Fin m → Term n) (t : Term m) :
    (s.expr v t).subst ρ = (slot ρ s).expr (fun i => (v i).subst ρ) t := by
  induction t with
  | var i => rfl
  | app f xs ih =>
    simp only [Slot.expr,appCode,substCons,Term.subst_one,substNum,subCode,substArgs,ih]


theorem subForm (s : Slot n) (σ : Slots n m) (A : Formula m) :
    (s.form σ A).subst ρ = (slot ρ s).form (replace ρ σ) A := by
  induction A with
  | falsum =>
    change (bottom : Term n).subst ρ = bottom
    simp only [bottom,substCons,Term.subst_zero]
  | eq x y =>
    change (equals (s.expr (σ 0) x) (s.expr (σ 0) y)).subst ρ = _
    simp only [equals,substCons,Term.subst_one,subExpr]
    rfl
  | conj a b l r =>
    change (Assembly.conj (s.form σ a) (s.form σ b)).subst ρ = _
    simp only [Assembly.conj,substCons,substNum,l,r]
    rfl
  | imp a b l r =>
    change (arrow (s.form σ a) (s.form σ b)).subst ρ = _
    simp only [arrow,substCons,substNum,l,r]
    rfl
  | all a h =>
    change (cons (.numeral 4) (s.form (Pattern.extend σ) a)).subst ρ = _
    rw [substCons,substNum,h,substExtend]
    rfl
  | ex a h =>
    change (cons (.numeral 5) (s.form (Pattern.extend σ) a)).subst ρ = _
    rw [substCons,substNum,h,substExtend]
    rfl

end TimeTravelZF.Arithmetic.Certificate.PathFold.Packed.Rename