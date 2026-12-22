import TimeTravelZF.CertificateGateChain
import TimeTravelZF.CertificatePolicyVerify

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open AddressCode (ctxCode)
variable {n d : Nat} {Δ : List (Formula n)}

structure Search (d : Nat) where
  base : Program d
  test : Program 2
  take : Program 2

namespace Search
variable (S : Search d)
def insert (x y p : Term n) := GateCode.select d (.binary S.test x p) (.binary S.take x p) y
def initial := Test.term (.numeral (n := 1) (program S.base))
def step := Test.term (S.insert (.var (n := 3) 0) (.var 1) (.var 2))
def machine := Lists.fold S.initial S.step
def symbol (x p : Term n) := Term.binary S.machine x p

def nilEq (p : Term n) : Proof Δ (.eq (S.symbol .zero p) (.numeral (program S.base))) := by
  let σ : Fin 1 → Term n := Fin.cases p Fin.elim0
  have h := Test.termEq (Δ := Δ) σ (.numeral (program S.base))
  rw [numberSubst] at h
  exact (foldNil S.initial S.step p).eqTrans h

def consEq (x y p : Term n) :
    Proof Δ (.eq (S.symbol (cons x y) p) (S.insert x (S.symbol y p) p)) := by
  let σ : Fin 3 → Term n := Fin.cases x (Fin.cases (S.symbol y p) (Fin.cases p Fin.elim0))
  have h := Test.termEq (Δ := Δ) σ (S.insert (.var 0) (.var 1) (.var 2))
  simp only [insert,GateCode.select,GateCode.less,GateCode.threeArgs,GateCode.app,
    cons,Term.subst_binary,numberSubst,Term.subst] at h
  exact (foldCons S.initial S.step x y p).eqTrans h

def choose (test take : Aux.F → Program d) (base : Program d) : Ctx → Program d
  | [] => base
  | A :: Γ => Program.ifOne (test A) (take A) (choose test take base Γ)

def compiles (u : Program 2) (f : Aux.F → Program d) (p : Nat) (Γ : Ctx) :=
  ∀ A ∈ Γ, u.eval (two (formulaCode A) p) = program (f A)

theorem machineEq {test take : Aux.F → Program d} {p : Nat} {Γ : Ctx}
    (ht : compiles S.test test p Γ) (ha : compiles S.take take p Γ) :
    S.machine.eval (two (ctxCode Γ) p) = program (choose test take S.base Γ) := by
  unfold machine ctxCode
  induction Γ with
  | nil =>
    rw [listCode_nil,Lists.fold_nil,choose]
    exact Pattern.numeralEval (Descend.single p) (program S.base)
  | cons A Γ ih =>
    have tail := ih (fun B b => ht B (List.mem_cons_of_mem _ b))
      (fun B b => ha B (List.mem_cons_of_mem _ b))
    rw [listCode_cons,Lists.fold_cons,tail,choose]
    exact GateCode.selectEq (ρ := three (formulaCode A) (program (choose test take S.base Γ)) p)
      (x := .binary S.test (.var 0) (.var 2)) (y := .binary S.take (.var 0) (.var 2))
      (z := .var 1) (a := test A) (b := take A) (c := choose test take S.base Γ)
      (ht A (by simp)) (ha A (by simp)) rfl

end Search
end TimeTravelZF.Arithmetic.Certificate.MinimumFold
