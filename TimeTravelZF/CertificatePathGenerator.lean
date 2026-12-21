import TimeTravelZF.CertificatePathEnvironment

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

open TreeScan.Travel.Inputs.Archive.Links (compatible sourceF)
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open Pattern (index up)
open Inaccessible.Induction.NumericBridge (quoted)

open TreeScan.Travel (fst snd)
open Target (unaryEq binaryEq)


open TreeScan.Travel.Agreement hiding project
open Walk (Action)
variable {t z : Term n}

open Template (Row Ambient pairMove)
open Template.Standard (Admissible)
variable {σ : Pattern.Slots n 2}

open Recover (ref)
open TreeScan (incBound withinFromSub extendBound)

open Fusion (admissible lifted)
open Script.Scan (nonzeroTerm liveEq)

open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
variable {g : Term n}

namespace Generator

def goal (back : Bool) (d i x y : Term n) :=
  if back then reverseEq i d x y else forwardEq i d x y

def assumptions (w g d x y : Term n) :=
  [envOk (Descent.room w d) g, expression w y, expression w x]

def generate (back : Bool) (w g d i x y : Term n) :
    Row (assumptions w g d x y) (Descent.room w d) g (goal back d i x y) := by
  let Γ := assumptions w g d x y
  have ctx : Proof Γ (envOk (Descent.room w d) g) := .logical (.premise .zero)
  have l : Proof Γ (expression w x) := .logical (.premise (.succ (.succ .zero)))
  have r : Proof Γ (expression w y) := .logical (.premise (.succ .zero))
  cases back with
  | false => exact bindForward d i l r (fromEnv ctx)
  | true => exact bindReverse d i l r (fromEnv ctx)

def emit (back : Bool) : Term 6 :=
  (generate back (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)).code

def machine (back : Bool) := Test.term (emit back)

def law (back : Bool) (w g d i x y c : Term n) :=
  Formula.imp (expression w x) (.imp (expression w y) (.imp (envOk (Descent.room w d) g)
    (checked c (Descent.room w d) g (goal back d i x y))))

def schema (back : Bool) (c : Term 6) :=
  law back (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) c

def derivation (back : Bool) : Proof [] (schema back (emit back)) :=
  .impIntro (.impIntro (.impIntro
    (generate back (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)).check))

theorem specialize (back : Bool) (c : Term 6) (ρ : Fin 6 → Term n) :
    (schema back c).subst ρ = law back (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (c.subst ρ) := by
  cases back <;>
    simp only [schema,law,expression,envOk,Descent.room,checked,seq,goal,forwardEq,reverseEq,
      equals,projected,inside,packed,SourceProgram.Checked.combine,appCode,cons,TupleSyntax.arithmetic,
      Walk.Action.term,Walk.left,Walk.value,Walk.Action.mode,Walk.parameter,
      Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,
      Term.subst_zero,numberSubst,Term.subst,ite_true,Bool.false_eq_true,ite_false]

def applyAt (back : Bool) (ρ : Fin 6 → Term n)
    (l : Proof Δ (expression (ρ 0) (ρ 4))) (r : Proof Δ (expression (ρ 0) (ρ 5)))
    (ctx : Proof Δ (envOk (Descent.room (ρ 0) (ρ 2)) (ρ 1))) :
    Proof Δ (checked (.app (machine back) ρ) (Descent.room (ρ 0) (ρ 2)) (ρ 1)
      (goal back (ρ 2) (ρ 3) (ρ 4) (ρ 5))) := by
  have h := PRA.Specialize.closed (Δ := Δ) ρ (derivation back)
  rw [specialize] at h
  exact (mapOne (course Base.proofStep) (Test.termEq ρ (emit back))).eqTrans
    (((h.impElim l).impElim r).impElim ctx)

def args (w g d i x y : Term n) : Fin 6 → Term n :=
  Fin.cases w (Fin.cases g (Fin.cases d (Fin.cases i (Fin.cases x (Fin.cases y Fin.elim0)))))

def run (back : Bool) (d i : Term n) (l : Proof Δ (expression w x))
    (r : Proof Δ (expression w y)) (ctx : Proof Δ (envOk (Descent.room w d) g)) :
    Proof Δ (checked (.app (machine back) (args w g d i x y)) (Descent.room w d) g
      (goal back d i x y)) :=
  applyAt back (args w g d i x y) l r ctx

end Generator

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path