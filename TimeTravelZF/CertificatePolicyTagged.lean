import TimeTravelZF.CertificatePolicyMarch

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

def taggedState (f : Fin n → Term m) {Γ : List (Formula m)} {j : Term m}
    (p : ArithmeticRow Γ (path k pol (b.subst f) (g.subst f) j))
    (q : ArithmeticRow Γ (A.subst (put j f))) :
    InductionRow (language k) Γ
      (Annotated.valid k b (tagged k pol g A) f (tapeAt k pol (g.subst f) j) j) := by
  refine .arithmetic (.conjIntro (.conjLeft p) ?_)
  rw [tagged,Formula.subst,formulaComp]
  refine .conjIntro ?_ ?_
  · simp only [recordAt,Formula.subst,tapeSub,rise,Term.subst_rename,
      put,Term.subst,Fin.cases_zero]
    exact .refl _
  · have eq : (fun i => (put (.var 0) (params n) i).subst
        (put j (put (tapeAt k pol (g.subst f) j) f))) = put j f := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [eq]
    exact q

def exclude (k : Nat) (pol : Program 3) (b g : Term n) (A : Formula (n+1)) :
    InductionRow (language k) Δ (.imp (A.instantiate .zero) (march k pol b g A).neg) := by
  let P := tagged k pol g A
  let Γ := march k pol b g A :: A.instantiate .zero :: Δ
  refine .impIntro (.impIntro (InductionRow.refute (language k) (Annotated.family b P)
    (Annotated.Guarded.beginAt (taggedState Term.var (j := .zero) ?_ ?_)) (Annotated.Guarded.advance ?_)))
  · rw [Term.subst_var,Term.subst_var]
    exact .conjLeft (.impElim (here (A := A) (.logical (.premise .zero)) .zero)
      (.logical (.premise (.succ .zero))))
  · exact .logical (.premise (.succ .zero))
  · let Ξ := Annotated.source k b P Γ
    have whole : ArithmeticRow Ξ (march k pol b g A).weaken.weaken :=
      .logical (.premise (.succ (.succ .zero)))
    have tag : ArithmeticRow Ξ P := .logical (.premise .zero)
    have first := (beyond whole (.var 0)).impElim tag.conjRight
    have second := (beyond whole (.unary .succ (.var 0))).impElim first.conjRight
    have eq := tag.conjLeft
    have param : g.subst (params n) = rise (rise g) := by
      unfold rise
      rw [← Term.subst_var ((g.rename _).rename _),Term.subst_rename,Term.subst_rename]
      rfl
    unfold recordAt at eq
    rw [← param] at eq
    have strict := (ArithmeticRow.binary Inaccessible.proper eq (.refl _)).eqTrans
      first.conjLeft.conjRight
    have next := taggedState (b := b) (g := g) (A := A) (params n) second.conjLeft first.conjRight
    exact Annotated.Guarded.extend strict next

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
