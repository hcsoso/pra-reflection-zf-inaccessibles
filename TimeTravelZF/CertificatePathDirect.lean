import TimeTravelZF.CertificatePathGenerator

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

namespace ArithmeticRead
variable {m : Nat} {xs : Fin m → Term n} {p q u v : Term n}
open TupleSyntax (arithmetic bin)

/-- At level zero keep the supplied expression literally, so that the
result of instantiating an arithmetic rule has the desired endpoints. -/
def direct (xs : Fin m → Term n) : Pattern.Slots n m
  | 0 => xs
  | j+1 => lifted .zero xs (j+1)

def directEq (xs : Fin m → Term n) (j : Nat) (i : Fin m) :
    Proof Δ (.eq (direct xs j i) (lifted .zero xs j i)) := by
  cases j with
  | zero => exact (Walk.raisedZero _).symmEq
  | succ => exact .refl _

def directValid (h : ∀ i, Proof Δ (expression w (xs i))) : Admissible Δ (direct xs) w where
  valid j i := by
    cases j with
    | zero => exact h i
    | succ j =>
      have s : Proof Δ (.eq (Pattern.width (Descent.room w .zero) (j+1)) (Pattern.width w (j+1))) := by
        suffices ∀ m, Proof Δ (.eq (Pattern.width (Descent.room w .zero) m) (Pattern.width w m)) from this _
        intro m
        induction m with
        | zero => exact addZero w
        | succ m ih => exact mapOne .succ ih
      exact (mapTwo Expression.valid (.refl _) s.symmEq).eqTrans ((admissible .zero h).valid _ _)
  stable := {
    shift := fun j k le i => (Template.Root.congr .shift _ (directEq _ _ _)).eqTrans
      (((admissible .zero h).stable.shift j k le i).eqTrans (directEq _ _ _).symmEq)
    subst := fun j k le i t => (Template.Root.congr (.inst t) _ (directEq _ _ _)).eqTrans
      (((admissible .zero h).stable.subst j k le i t).eqTrans (directEq _ _ _).symmEq)
  }

def unaryLaw (f : Program 1) : Proof (n := 2) [] (.imp (.eq (.var 0) (.var 1))
    (.eq (.unary f (.var 0)) (.unary f (.var 1)))) :=
  .impIntro (mapOne f (.logical (.premise .zero)))

def unaryRow (f : Program 1) (ctx : Proof Δ (envOk w g))
    (l : Proof Δ (expression w x)) (r : Proof Δ (expression w y))
    (h : Row Δ w g (equals x y)) : Row Δ w g (equals (unary f x) (unary f y)) := by
  have valid : ∀ i, Proof Δ (expression w (pairSlots x y i)) := by
    intro i
    exact Fin.cases l (Fin.cases r (fun k => Fin.elim0 k)) i
  have a := Template.Standard.applyFixed (directValid valid) (fromEnv ctx) (unaryLaw f)
  have z := equalsOk (appOne f l) (appOne f r)
  exact ⟨_,applyRow ctx z a.check h.check⟩

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path