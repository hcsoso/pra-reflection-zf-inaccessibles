import TimeTravelZF.CertificatePolicyPrefix

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000

open Annotated (put params)
variable {A : Formula (n+1)}

def march (k : Nat) (pol : Program 3) (b g : Term n) (A : Formula (n+1)) :=
  Formula.all (.imp A (.conj (path k pol (rise b) (rise g) (.var 0)) (atSuccessor A)))

def tagged (k : Nat) (pol : Program 3) (g : Term n) (A : Formula (n+1)) :=
  Formula.conj (recordAt k pol g) (A.subst (put (.var 0) (params n)))

theorem successorSub (A : Formula (n+1)) (f : Fin n → Term m) (x : Term m) :
    (atSuccessor A).subst (put x f) = A.subst (put (.unary .succ x) f) := by
  rw [atSuccessor,formulaComp]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => simp only [Fin.cases_zero,Term.subst_unary,Term.subst,put]
  | succ i => simp only [Fin.cases_succ,Term.subst,put]

theorem pathSub (k : Nat) (pol : Program 3) (b g : Term n) (f : Fin n → Term m) (x : Term m) :
    (path k pol (rise b) (rise g) (.var 0)).subst (put x f) =
      path k pol (b.subst f) (g.subst f) x := by
  simp only [path,Formula.subst,Term.subst_binary,Term.subst_one,Term.subst_unary,
    tapeSub,rise,Term.subst_rename,Term.subst,put,Fin.cases_zero]
  rfl

theorem marchSub (k : Nat) (pol : Program 3) (b g : Term n) (A : Formula (n+1))
    (f : Fin n → Term m) (x : Term m) :
    (Formula.imp A (.conj (path k pol (rise b) (rise g) (.var 0))
      (atSuccessor A))).subst (put x f) =
      Formula.imp (A.subst (put x f)) (.conj (path k pol (b.subst f) (g.subst f) x)
        (A.subst (put (.unary .succ x) f))) := by
  rw [Formula.subst,Formula.subst,pathSub,successorSub]

def here (h : ArithmeticRow Δ (march k pol b g A)) (x : Term n) :
    ArithmeticRow Δ (.imp (A.instantiate x) (.conj (path k pol b g x)
      (A.instantiate (.unary .succ x)))) := by
  have e := ArithmeticRow.allElim x h
  have eq := marchSub k pol b g A Term.var x
  rw [Term.subst_var,Term.subst_var] at eq
  unfold Formula.instantiate at e
  rw [show Fin.cases x Term.var = put x (Term.var (n := n)) by rfl,eq] at e
  exact e

def beyond {Ξ : List (Formula (n+2))} (h : ArithmeticRow Ξ (march k pol b g A).weaken.weaken)
    (x : Term (n+2)) :
    ArithmeticRow Ξ (.imp (A.subst (put x (params n))) (.conj
      (path k pol (b.subst (params n)) (g.subst (params n)) x)
      (A.subst (put (.unary .succ x) (params n))))) := by
  let D := Formula.imp A (.conj (path k pol (rise b) (rise g) (.var 0)) (atSuccessor A))
  let up (j : Nat) : Fin (j+1) → Fin (j+2) := Fin.cases 0 (fun i => i.succ.succ)
  have e := ArithmeticRow.allElim x h
  change ArithmeticRow Ξ (((D.rename (up n)).rename (up (n+1))).instantiate x) at e
  rw [Formula.instantiate,Formula.subst_rename,Formula.subst_rename] at e
  have eq : (put x Term.var ∘ up (n+1)) ∘ up n = put x (params n) := by
    funext i
    cases i using Fin.cases <;> rfl
  change ArithmeticRow Ξ (D.subst ((put x Term.var ∘ up (n+1)) ∘ up n)) at e
  rw [eq] at e
  unfold D at e
  rw [marchSub] at e
  exact e

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
