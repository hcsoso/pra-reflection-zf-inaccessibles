import TimeTravelZF.CertificateSessionMinimumSeedLinkCreditCases

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.Root
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open ClaimCode TreeScan
open Template (Row pairMove)
open ClaimCode.Matching (linksAt numbers)
open ClaimCode.Path (fromEnv packed component componentOk)
open ClaimCode.Path.ArithmeticRead (directValid)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n : Nat} {Δ : List (Formula n)} {w g m i j k p d x y : Term n}
set_option maxHeartbeats 1250000

open ClaimCode.Path.ArithmeticRead (Equality accepted)
open ClaimCode.Path (raised projectLow projectPlus)
open Translation (split)
open Walk (Action)
open TreeScan.Travel (fst snd pair)
open Bounds (inTerm inAtom inForm)
open SeedDescent.DepthFold (Blueprint Contract Check)
variable {a b t z q : Term n} {back : Bool}

namespace Scope

open ClaimCode.Path.ArithmeticRead.Logic (transfer Link openLink retarget formMove)
open SeedDescent.DepthFold (four)
open ClaimCode.Path.ArithmeticRead (extract)

open ClaimCode.Path.ArithmeticRead.Logic (recode)

namespace Rules

def statement (back : Bool) (m g d x p : Term n) :=
  Formula.imp (envOk (widthAt m d) g)
    (transfer (widthAt m d) g (atom back m d x) (atom (!back) m d x) p)
def data (m g d x p : Term n) : Fin 5 → Term n := Fin.cases m (four g d x p)
def schema (back : Bool) : Formula 5 := statement back (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)

theorem plain (back : Bool) : QuantifierFree (schema back) :=
  .imp (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))

theorem specialize (back : Bool) (m g d x p : Term n) :
    (schema back).subst (data m g d x p) = statement back m g d x p := by
  simp only [schema,statement,envOk,widthAt,baseWidth,Descent.room,transfer,well,
    Assembly.checked,seq,arrow,cons,Formula.subst,subAtom,Term.subst_binary,
    Term.subst_unary,Term.subst_one,numberSubst]
  rfl

def removePair (back : Bool) (m g d x p : Term n)
    (h : Proof Δ (atomLaw back (pair m g) d x p)) :
    Proof Δ (statement back m g d x p) := by
  rw [← specialize]
  refine AnswerCode.Route.Compiler.transport (plain back)
    (σ := data (fst (pair m g)) (snd (pair m g)) d x p) ?_ ?_
  · intro i
    exact Fin.cases (pairFields.left m g) (Fin.cases (pairFields.right m g)
      (Fin.cases (.refl d) (Fin.cases (.refl x) (Fin.cases (.refl p) (fun l => Fin.elim0 l))))) i
  · rw [specialize]
    exact h

def machine (back : Bool) : Program 4 :=
  TreeScan.Travel.Inputs.Test.term (output back (pair (.var 0) (.var 1)) (.var 2) (.var 3))

def machineEq (back : Bool) (m g d x : Term n) :
    Proof Δ (.eq (emit machine back m g d x) (output back (pair m g) d x)) := by
  have h := TreeScan.Travel.Inputs.Test.termEq (Δ := Δ) (four m g d x)
    (output back (pair (.var 0) (.var 1)) (.var 2) (.var 3))
  simp only [output,SeedDescent.DepthFold.Rules.atom,SeedDescent.DepthFold.runSub,
    TreeScan.Travel.pair,Term.subst_binary] at h
  exact h

def atSyntax (back : Bool) (m d a : Term n) :
    Proof Δ (.eq (formula back m d (cons .zero a)) (atom back m d a)) := by
  cases back with
  | false => exact formMove _ _ (TupleSyntax.atomEq _ _)
  | true => exact mapTwo Shift.form (Translation.atomEq _ _) (.refl d)

def atContext (back : Bool) (ctx : Proof Δ (envOk (widthAt m d) g))
    (ok : Proof Δ (inForm (Descent.room m d) (cons .zero a))) :
    Proof Δ (transfer (widthAt m d) g (formula back m d (cons .zero a))
      (formula (!back) m d (cons .zero a)) (emit machine back m g d a)) := by
  have h := SeedDescent.Tests.Laws.widen
    (mapTwo .add (pairFields.left m g).symmEq (.refl d)) ok
  have s := proveAt back (pair m g) d (Bounds.transport (Bounds.atomicArity a) h)
  exact retarget (atSyntax _ _ _ _) (atSyntax _ _ _ _)
    (recode (machineEq back m g d a) ((removePair back m g d a _ s).impElim ctx))

def atoms : Atoms where
  code := machine
  atAtom := by
    intro l Γ y back m g d ok
    have h := atContext back (nilEnv _) ok
    refine .conjIntro h.conjLeft (.conjIntro h.conjRight.conjLeft (.impIntro ?_))
    let H := envOk (widthAt m d) g
    have ctx : Proof (H :: Γ) H := .logical (.premise .zero)
    exact (atContext back ctx (PRA.under H ok)).conjRight.conjRight

end Rules

end Scope

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.Root
