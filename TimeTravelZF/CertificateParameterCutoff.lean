import TimeTravelZF.CertificateParameterAnnotated

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

def atIndex (h : ArithmeticRow Δ (infinite k pol b g)) (idx : Term n) :
    ArithmeticRow Δ (path k pol b g idx) := by
  have v := ArithmeticRow.allElim idx h
  simp only [Formula.instantiate,path,Formula.subst,Term.subst_binary,Term.subst_one,
    Term.subst_unary,tapeSub,dropRise,Term.subst,Fin.cases_zero] at v
  exact v


def exhibit (σ : Fin n → Term m) {Γ : List (Formula m)} {j : Term m}
    (h : ArithmeticRow Γ (path k pol (b.subst σ) (g.subst σ) j)) :
    InductionRow (language k) Γ
      (Annotated.valid k b (recordAt k pol g) σ (tapeAt k pol (g.subst σ) j) j) := by
  refine .arithmetic (.conjIntro (.conjLeft h) ?_)
  simp only [recordAt,Formula.subst,tapeSub,rise,Term.subst_rename,
    Annotated.put,Term.subst,Fin.cases_zero]
  exact .refl _

def impossible (k : Nat) (pol : Program 3) (b g : Term n) :
    InductionRow (language k) Δ (infinite k pol b g).neg := by
  let A := infinite k pol b g
  let P := recordAt k pol g
  let Γ := A :: Δ
  refine .impIntro (InductionRow.refute (language k) (Annotated.family b P)
    (Annotated.Guarded.beginAt (exhibit Term.var (j := .zero) ?_)) (Annotated.Guarded.advance ?_))
  · rw [Term.subst_var,Term.subst_var]
    exact atIndex (.logical (.premise .zero)) _
  · let Ξ := Annotated.source k b P Γ
    have whole : ArithmeticRow Ξ A.weaken.weaken := .logical (.premise (.succ (.succ .zero)))
    unfold A at whole
    rw [liftPath,liftPath] at whole
    have eq : ArithmeticRow Ξ P := .logical (.premise .zero)
    have next := ArithmeticRow.conjRight (atIndex whole (.var 0))
    have strict := (ArithmeticRow.binary Inaccessible.proper eq (.refl _)).eqTrans next
    have paramsEq (z : Term n) : z.subst (Annotated.params n) = rise (rise z) := by
      unfold rise
      rw [← Term.subst_var ((z.rename _).rename _),Term.subst_rename,Term.subst_rename]
      rfl
    have h := atIndex whole (.unary .succ (.var 0))
    rw [← paramsEq,← paramsEq] at h
    have v := exhibit (b := b) (g := g) (Annotated.params n) h
    rw [paramsEq] at v
    exact Annotated.Guarded.extend strict v




def allowed (h : ArithmeticRow Δ (failure k pol g).neg) (idx : Term n) :
    ArithmeticRow Δ (Inputs.passes (checks k pol) idx g) := by
  refine .impElim (.peirce (B := .falsum)) (.impIntro (.absurd
    (.impElim (ArithmeticRow.under _ h) (.exIntro idx ?_))))
  simp only [Formula.instantiate,Formula.neg,Formula.subst,Inputs.passes,Inputs.bad,
    Term.subst_binary,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
  exact .logical (.premise .zero)

def PathLaw (k : Nat) (pol : Program 3) :=
  ∀ {j : Nat} {Γ : List (Formula j)} {c a i : Term j},
    ArithmeticRow Γ (Inputs.passes (checks k pol) (.unary .succ i) (Launch.root k c a)) →
    ArithmeticRow Γ (path k pol (Launch.amount c) (Launch.root k c a) i)

def missed (k : Nat) (pol : Program 3) (c a : Term n) (pathFrom : PathLaw k pol) :
    InductionRow (language k) Δ (failure k pol (Launch.root k c a)) := by
  refine .mp (.arithmetic (.peirce (B := .falsum))) (.impIntro ?_)
  refine .mp (.arithmetic (.impIntro (.absurd (.logical (.premise .zero)))))
    (.mp (impossible k pol (Launch.amount c) (Launch.root k c a)) (.arithmetic (.allIntro ?_)))
  let A := (failure k pol (Launch.root k c a)).neg
  have no : ArithmeticRow (A.weaken :: Δ.map Formula.weaken) A.weaken := .logical (.premise .zero)
  have lift : A.weaken = (failure k pol (rise (Launch.root k c a))).neg := by
    simp only [A,failure,Inputs.passes,Inputs.bad,Formula.neg,Formula.weaken,Formula.rename,Term.rename_binary,
      Term.rename_zero,Term.rename,Fin.cases_zero]
    have r (z : Term n) :
        (rise z).rename (Fin.cases 0 (fun i => i.succ.succ)) = rise (rise z) := by
      unfold rise
      rw [← Term.subst_var ((z.rename _).rename _),Term.subst_rename,Term.subst_rename,
        ← Term.subst_var ((z.rename _).rename _),Term.subst_rename,Term.subst_rename]
      rfl
    rw [r]
  have stop : ArithmeticRow (A.weaken :: Δ.map Formula.weaken) (failure k pol (rise (Launch.root k c a))).neg := lift ▸ no
  rw [rootRise] at stop
  rw [rootRise]
  simp only [Launch.amount,rise,Term.rename_unary]
  exact pathFrom (allowed stop (.unary .succ (.var 0)))

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
