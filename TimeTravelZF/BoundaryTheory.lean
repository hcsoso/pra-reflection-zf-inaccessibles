import TimeTravelZF.BoundaryUniverse
import TimeTravelZF.Checker

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Theory
open Arithmetic Arithmetic.Program Arithmetic.Stopping ZF.Boundary

/-- Use the ordinary script rules throughout. A positive boundary count
adds one closed assumption to the initial context. -/
def proves (n : Nat) (d : ZF.Script) (A : ZF.Formula) : Bool :=
  decide (A.Scoped 0) && d.check 0 (A.neg :: assumptions n)

def refutes (n : Nat) (d : ZF.Script) : Bool := d.check 0 (assumptions n)

theorem proves_zero (d : ZF.Script) (A : ZF.Formula) : proves 0 d A = d.proves A := rfl
theorem refutes_zero (d : ZF.Script) : refutes 0 d = d.contradiction := rfl

def roots (m n : Nat) : Program m :=
  match n with
  | 0 => .zero m
  | k+1 => nodeCode.apply₂ (fixedZF m (.ex (tower k))) (.zero m)

theorem rootsOK {m : Nat} (n : Nat) (ρ : Fin m → Nat) :
    (roots m n).eval ρ = ZF.contextCode (assumptions n) := by
  cases n with
  | zero => rfl
  | succ k => rw [roots,app₂,eval_nodeCode,eval_fixedZF]; rfl

def run := scriptAccept (Rule.expandProgram axiomCode)

theorem runOK (p : Nat) (Γ : ZF.Context) :
    run.eval (two p (ZF.contextCode Γ)) = 1 ↔
      ∃ d : ZF.Script, d.code = p ∧ d.check 0 Γ = true :=
  (eval_scriptAccept _ (Rule.eval_expandProgram axiomCode eval_axiomCode) p Γ).trans
    ZF.ScriptStack.accepts_iff

def refute (n : Nat) : Program 1 := run.apply₂ (.proj 0) (roots 1 n)
def denial (n : Nat) : Program 2 :=
  nodeCode.apply₂ (nodeCode.apply₂ (constNat 2 2) (.proj 1)) (roots 2 n)

def checkRaw (n : Nat) : Program 2 :=
  let closed := scopedZF.apply₂ (.zero 2) (.proj 1)
  ifZero.apply₃ closed (.zero 2) (run.apply₂ (.proj 0) (denial n))

theorem refute_zero : refute 0 = refuteZF := rfl

theorem refuteOK (n p : Nat) :
    (refute n).eval (Fin.cases p Fin.elim0) = 1 ↔
      ∃ d : ZF.Script, d.code = p ∧ refutes n d = true := by
  rw [refute,app₂,rootsOK]
  exact runOK _ _

theorem denialOK (n p : Nat) (A : ZF.Formula) :
    (denial n).eval (two p A.code) = ZF.contextCode (A.neg :: assumptions n) := by
  rw [denial,app₂,eval_nodeCode,app₂,eval_nodeCode,eval_constNat,rootsOK]
  rfl

theorem guard_iff (a val : Nat) :
    ifZero.eval (three (scopedZF.eval (two 0 a)) 0 val) = 1 ↔
      ∃ A : ZF.Formula, A.code = a ∧ A.Scoped 0 ∧ val = 1 := by
  rw [eval_ifZero]
  by_cases ok : ∃ A : ZF.Formula, A.code = a ∧ A.Scoped 0
  · rw [(eval_scopedZF 0 a).mpr ok, ite_eq_right (by decide : (1 : Nat) ≠ 0)]
    obtain ⟨A,e,h⟩ := ok
    exact ⟨fun yes => ⟨A,e,h,yes⟩,fun ⟨_,_,_,yes⟩ => yes⟩
  · rw [(eval_scopedZF_zero 0 a).mpr ok, ite_eq_left rfl]
    exact ⟨fun h => False.elim (Nat.zero_ne_one h),
      fun ⟨A,e,ha,_⟩ => False.elim (ok ⟨A,e,ha⟩)⟩

def outcome (n p a : Nat) := run.eval (two p ((denial n).eval (two p a)))

theorem outcomeOK (n p : Nat) (A : ZF.Formula) :
    outcome n p A.code = 1 ↔
      ∃ d : ZF.Script, d.code = p ∧ d.check 0 (A.neg :: assumptions n) = true := by
  have h := congrArg (fun y => run.eval (two p y)) (denialOK n p A)
  exact (iff_of_eq (congrArg (fun z : Nat => z = 1) h)).trans (runOK p (A.neg :: assumptions n))

theorem checked_iff (n p a : Nat) (val : Nat)
    (hval : val = outcome n p a) :
    ifZero.eval (three (scopedZF.eval (two 0 a)) 0 val) = 1 ↔
      ∃ d : ZF.Script, ∃ A : ZF.Formula, d.code = p ∧ A.code = a ∧ proves n d A = true := by
  rw [guard_iff]
  constructor
  · rintro ⟨A,e,ha,h⟩
    have hv := (congrArg (outcome n p) e).trans (hval.symm.trans h)
    obtain ⟨d,hd,hcheck⟩ := (outcomeOK n p A).mp hv
    exact ⟨d,A,hd,e,(Bool.and_eq_true _ _).mpr ⟨decide_eq_true ha,hcheck⟩⟩
  · rintro ⟨d,A,hd,e,h⟩
    have r := (Bool.and_eq_true _ _).mp h
    have hv := (outcomeOK n p A).mpr ⟨d,hd,r.2⟩
    exact ⟨A,e,of_decide_eq_true r.1,hval.trans ((congrArg (outcome n p) e.symm).trans hv)⟩

theorem evalCheck (gate body arg : Program 2) (p a : Nat) :
    (ifZero.apply₃ (gate.apply₂ (.zero 2) (.proj 1)) (.zero 2)
      (body.apply₂ (.proj 0) arg)).eval (two p a) =
    ifZero.eval (three (gate.eval (two 0 a)) 0 (body.eval (two p (arg.eval (two p a))))) := rfl

theorem checkRawOK (n p a : Nat) :
    (checkRaw n).eval (two p a) = 1 ↔
      ∃ d : ZF.Script, ∃ A : ZF.Formula, d.code = p ∧ A.code = a ∧ proves n d A = true :=
  (iff_of_eq (congrArg (fun z : Nat => z = 1) (evalCheck scopedZF run (denial n) p a))).trans
    (checked_iff n p a (run.eval (two p ((denial n).eval (two p a)))) rfl)

def check : Nat → Program 2
  | 0 => checkZF
  | n+1 => checkRaw (n+1)

theorem checkOK (n p a : Nat) :
    (check n).eval (two p a) = 1 ↔
      ∃ d : ZF.Script, ∃ A : ZF.Formula, d.code = p ∧ A.code = a ∧ proves n d A = true := by
  cases n with
  | zero => exact eval_checkZF_iff p a
  | succ k => exact checkRawOK (k+1) p a

def consistency (n : Nat) : PRLogic.Formula 0 :=
  .all (.neg (.eq (.unary (refute n) (.var 0)) .one))

theorem consistency_zero : consistency 0 = conZF := rfl

theorem consistency_iff (n : Nat) :
    (consistency n).Holds Fin.elim0 ↔ ¬ ∃ d : ZF.Script, refutes n d = true := by
  simp only [consistency, PRLogic.Formula.Holds, PRLogic.Formula.neg, PRLogic.Term.eval_unary]
  change (∀ p, ¬ (refute n).eval (Fin.cases p Fin.elim0) = 1) ↔ _
  simp only [refuteOK]
  constructor
  · rintro no ⟨d,h⟩
    exact no d.code ⟨d,rfl,h⟩
  · rintro no p ⟨d,_,h⟩
    exact no ⟨d,h⟩

universe u
variable {α : Type u} {R : α → α → Prop} {ρ : Nat → α}

/-- The extra initial formula requires precisely the prescribed chain.
These semantic checks are separate from the syntactic reductions. -/
theorem satisfies (n : Nat) (h : ∃ U, Tower R n U) :
    ZF.Script.Satisfied R ρ (assumptions (n+1)) :=
  (holds_positive R n ρ).mpr h

theorem proof_sound (model : ZF.Script.Models R) {n : Nat}
    (ctx : ZF.Script.Satisfied R ρ (assumptions n)) {d : ZF.Script} {A : ZF.Formula}
    (h : proves n d A = true) : A.Holds R ρ := by
  apply Classical.byContradiction
  intro no
  exact ZF.Script.sound model d ((Bool.and_eq_true _ _).mp h).2 (ctx.cons (A := A.neg) no)

theorem refutation_sound (model : ZF.Script.Models R) {n : Nat}
    (ctx : ZF.Script.Satisfied R ρ (assumptions n)) {d : ZF.Script}
    (h : refutes n d = true) : False :=
  ZF.Script.sound model d h ctx

end TimeTravelZF.Inaccessible.Theory
