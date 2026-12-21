import TimeTravelZF.CertificateRankCharge

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission.Verify
open Program Stopping Coding PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open TreeScan.Travel.Inputs
open TreeScan.Travel.Funding (required)
open Archive.Links (sourceF)
open Parameter.Gates
open Template (Row)
variable {n : Nat} {Γ : List (Formula n)} {S : Slot 2}
variable {p q : Program 1} {t x y z : Term n}
set_option maxHeartbeats 1200000

def lowerTest (p : Program 1) :=
  let h := Test.term amount
  equalP (add.apply₂ h (sub.apply₂ p h)) p
def check (p : Program 1) := andP Frozen.arithmeticTest (lowerTest p)
def accept (q p : Program 1) := Frozen.broaden q (check p)

def ceiling (p : Program 1) (t : Term n) :=
  lower (.unary p t) (.unary .succ (required (sourceF t)))

def comparisonAt (gt : 3 < S.arity) (p : Program 1) (t : Term n) :
    Procedure S Γ (relates (ceiling p t) (.unary (lowerTest p) t)) := by
  let σ : Fin 1 → Term n := Fin.cases t Fin.elim0
  have e : ArithmeticRow Γ (.eq (.app (Test.term amount) σ) (.unary .succ (required (sourceF t)))) :=
    by
      have v := ArithmeticRow.evalUnary (Δ := Γ) σ amount
      simp only [amount,required,sourceF,TreeScan.Travel.fst,TreeScan.Travel.snd,Term.subst_unary,
        Term.subst,σ,Fin.cases_zero] at v
      exact v
  have u := ArithmeticRow.refl (Δ := Γ) (.app p σ)
  exact Gates.equal gt (comparison (.binaryApp .add e (.binaryApp .sub u e)) u)

def paid (gt : 3 < S.arity) (a : Procedure S Γ (.eq (.unary Frozen.arithmeticTest t) .one))
    (h : Procedure S Γ (ceiling p t)) :
    Procedure S Γ (.eq (.unary (check p) t) .one) := by
  let σ : Fin 1 → Term n := Fin.cases t Fin.elim0
  have branch := Gates.choose (Δ := Γ) gt (selection (.refl (.app Frozen.arithmeticTest σ))
    (.refl (.app (lowerTest p) σ)) (.numeral σ 0))
  exact Procedure.chainEq gt (branch.conjLeft.impElim a)
    ((comparisonAt gt p t).conjLeft.impElim h)

def fallback (h : ArithmeticRow Γ (branches x x y z)) (e : ArithmeticRow Γ (.eq y .one)) :
    ArithmeticRow Γ (.eq z .one) := by
  refine Gates.split (.eq x .one) ?_ ?_
  · have yes : ArithmeticRow (.eq x .one :: Γ) (.eq x .one) := .logical (.premise .zero)
    exact ((ArithmeticRow.under _ h.conjLeft).impElim yes).eqTrans yes
  · exact ((ArithmeticRow.under _ h.conjRight).impElim
      (.logical (.premise .zero))).eqTrans (.under _ e)

def includeExtra (gt : 3 < S.arity) (q : Program 1)
    (h : Procedure S Γ (Frozen.added p t)) :
    Procedure S Γ (.eq (.unary (Frozen.broaden q p) t) .one) := by
  let σ : Fin 1 → Term n := Fin.cases t Fin.elim0
  let u := Test.code (Frozen.added p (.var (n := 1) 0))
  have branch := Gates.choose (Δ := Γ) gt (selection (.refl (.app q σ))
    (.refl (.app q σ)) (.refl (.app u σ)))
  have extra : Procedure S Γ (.eq (.app u σ) .one) := by
    have test := Gates.testLaw (Δ := Γ) (by decide : 1 ≠ 3) gt σ
      (Frozen.added p (.var 0)) ⟨trivial,trivial⟩
    refine test.conjLeft.impElim ?_
    simp only [Frozen.added,Frozen.late,lower,Provenance.key,Script.Scan.hd,TreeScan.Travel.fst,TreeScan.Travel.snd,
      Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store.frameOf,
      Formula.subst,Term.subst_binary,
      Term.subst_unary,Term.subst_one,Inaccessible.Deduction.Permanent.Merge.Reserve.History.numberSubst,
      Term.subst,Fin.cases_zero,σ]
    exact h
  exact .impElim (.impElim (.small gt (.impIntro (.impIntro (fallback
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))) branch) extra

def admitLaw (q p : Program 1) (t : Term n) :=
  Formula.imp (Frozen.late t) (.imp (.eq (.unary Frozen.arithmeticTest t) .one)
    (.imp (ceiling p t) (.eq (.unary (accept q p) t) .one)))

def admit (gt : 3 < S.arity) (q p : Program 1) (t : Term n) :
    Procedure S Γ (admitLaw q p t) := by
  refine .impIntro (.impIntro (.impIntro (includeExtra gt q ?_)))
  let Δ := ceiling p t :: .eq (.unary Frozen.arithmeticTest t) .one :: Frozen.late t :: Γ
  have a : Procedure S Δ (Frozen.late t) := .logical (.premise (.succ (.succ .zero)))
  have b : Procedure S Δ (.eq (.unary (check p) t) .one) :=
    paid gt (.logical (.premise (.succ .zero))) (.logical (.premise .zero))
  exact .impElim (.impElim (.small gt (.impIntro (.impIntro
    (.conjIntro (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))) a) b

end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
