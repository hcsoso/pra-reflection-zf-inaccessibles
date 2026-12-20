import TimeTravelZF.CertificateMenuGate

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate
open Program Stopping Coding PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open TreeScan.Travel.Inputs
open Pattern (eval)
namespace MenuCode

def layer : Term 4 :=
  PathCode.either 3 (MenuGate.rule (.var 2) (.var 3) (.var 0)) (.var 1)

def data (j z m a : Nat) : Fin 4 → Nat := Fin.cases j (three z m a)

theorem layerEq {m : Nat} {A : Signed.Formula} (ok : A.arity ≤ m)
    (j : Nat) (p : Program 3) :
    (Test.term layer).eval (data j (program p) m A.code) =
      program (TreeScan.eitherP (Specialize.rule A m j) p) := by
  let ρ := data j (program p) m A.code
  have hm : eval ρ (.var 2) = m := rfl
  have ha : eval ρ (.var 3) = A.code := rfl
  have hj : eval ρ (.var 0) = j := rfl
  have hp : eval ρ (.var 1) = program p := rfl
  exact PathCode.eitherEq (MenuGate.ruleEq ok hm ha hj) hp

def build (q : Program 3) :=
  Program.recNat (constNat 2 (program q)) (Test.term layer)

theorem step (f : Program 2) (g : Program 4) (j m a : Nat) :
    (Program.recNat f g).eval (three (j+1) m a) =
      g.eval (data j ((Program.recNat f g).eval (three j m a)) m a) := rfl

theorem buildEq {m : Nat} {A : Signed.Formula} (ok : A.arity ≤ m)
    (q : Program 3) (j : Nat) :
    (build q).eval (three j m A.code) = program (Specialize.menu A m q j) := by
  unfold build
  induction j with
  | zero => exact eval_constNat (program q) (Stopping.two m A.code)
  | succ j ih => rw [step,ih,layerEq ok,Specialize.menu]

def menu (k : Nat) : Term 2 :=
  .ternary (build (Specialize.extra k)) (.var 0) (.var 0) (.var 1)

theorem diagonal (f : Program 3) (m a : Nat) :
    eval (Stopping.two m a) (.ternary f (.var 0) (.var 0) (.var 1)) =
      f.eval (three m m a) := rfl

theorem menuEq (k : Nat) {m : Nat} {A : Signed.Formula} (ok : A.arity ≤ m) :
    eval (two m A.code) (menu k) =
      program (Specialize.menu A m (Specialize.extra k) m) :=
  (diagonal (build (Specialize.extra k)) m A.code).trans (buildEq ok (Specialize.extra k) m)

end MenuCode

theorem Uniform.controllerSymbols (k : Nat) :
    ∃ t : Term 2, ∀ (m : Nat) (A : Signed.Formula) (ok : A.arity ≤ m),
      eval (two m A.code) t = program (Volume.controller k A ok) := by
  obtain ⟨u,h⟩ := Uniform.readProgram
  exact ⟨ScannerCode.controller u (MenuCode.menu k),fun m A ok =>
    ScannerCode.controllerEq k ok (h m A ok) (MenuCode.menuEq k ok)⟩

end TimeTravelZF.Arithmetic.Certificate
