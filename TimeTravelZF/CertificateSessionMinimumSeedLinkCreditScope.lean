import TimeTravelZF.CertificateSessionMinimumSeedLinkCreditVector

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

open Walk (Action)
open ClaimCode.Path.ArithmeticRead
open Bounds (inForm)
namespace Scope

def readTerm (back : Bool) (m d a : Term n) :=
  if back then Action.term .shift d (Translation.arithmetic a d)
  else Action.term (.inst (tuple m)) d (TupleSyntax.arithmetic a d)

def atom (back : Bool) (m d a : Term n) :=
  if back then Action.form .shift d (Translation.atomic a d)
  else Action.form (.inst (tuple m)) d (TupleSyntax.atomic a d)

def formula (back : Bool) (m d a : Term n) :=
  if back then Action.form .shift d (Translation.translated a d)
  else Action.form (.inst (tuple m)) d (TupleSyntax.translated a d)

def correct (back : Bool) (m g d a p : Term n) :=
  Logic.invariant (Descent.room (baseWidth m) d) g (formula back m d a) (formula (!back) m d a) p

def emit (f : Bool → Program 4) (back : Bool) (m g d a : Term n) :=
  Term.app (f back) (Fin.cases m (Fin.cases g (slots d a)))

structure Atoms where
  code : Bool → Program 4
  atAtom : ∀ {l : Nat} {Γ : List (Formula l)} {a : Term l} (back : Bool) (m g d : Term l),
    Proof Γ (inForm (Descent.room m d) (cons .zero a)) →
    Proof Γ (correct back m g d (cons .zero a) (emit code back m g d a))

theorem subEmit {l : Nat} (σ : Fin n → Term l) (f : Bool → Program 4) (back : Bool) :
    (emit f back m g d x).subst σ =
      emit f back (m.subst σ) (g.subst σ) (d.subst σ) (x.subst σ) := by
  unfold emit
  rw [Term.subst]
  congr 1
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)))) i <;> rfl

theorem subTuple {l : Nat} (σ : Fin n → Term l) :
    (tuple m).subst σ = tuple (m.subst σ) := subVec σ false

theorem subFormula {l : Nat} (σ : Fin n → Term l) (back : Bool) :
    (formula back m d x).subst σ = formula back (m.subst σ) (d.subst σ) (x.subst σ) := by
  cases back <;> simp only [formula,Action.form,Action.formulaMode,Translation.translated,
    TupleSyntax.translated,Walk.value,subTuple,
    Bool.false_eq_true,ite_false,ite_true,Term.subst_binary,Term.subst_ternary]

end Scope

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.Root
