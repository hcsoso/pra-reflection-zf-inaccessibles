import TimeTravelZF.CertificateSessionMinimumSeedLinkCreditScope
import TimeTravelZF.CertificateFoldTruth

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

namespace Logic
open Translation (split)
variable {e : Term n} {back : Bool}

open Maximal (existsCode)
open Assembly (row)

namespace RootFold
open Machine hiding Frame Case change dispatch evaluate node down upEq atAnd atAtom atNeg atEx
open Uniform.Fields.Root (baseWidth)
open Uniform.Fields.Root.Scope (Atoms subFormula subEmit)
open Uniform.Fields.Root
set_option maxHeartbeats 1800000
open TreeScan.Travel (pair)
open Atomic (hd tl lhsAt rhsAt tag)
open Script.Scan (scopeValue)
open Bounds (inForm)
variable {r s k : Term n}

def readNeg (back : Bool) (w d a : Term n) :
    Proof Δ (.eq (Scope.formula back w d (cons .one a)) (Assembly.neg (Scope.formula back w d a))) := by
  have h := fun (t j : Term n) => (formMove (Δ := Δ) j t (TupleSyntax.negEq a j)).eqTrans
    (negateAction (.inst t) (d := j) (.refl _))
  cases back with
  | false => exact h _ _
  | true => exact (mapTwo Shift.form (Translation.negEq a d) (.refl d)).eqTrans (negateAction .shift (d := d) (.refl _))

def readAnd (back : Bool) (w d a b : Term n) :
    Proof Δ (.eq (Scope.formula back w d (split (.numeral 2) a b))
      (Assembly.conj (Scope.formula back w d a) (Scope.formula back w d b))) := by
  have h := fun (t j : Term n) => (formMove (Δ := Δ) j t (TupleSyntax.andEq a b j)).eqTrans
    (Action.connective _ 1 (by decide) (by decide) _ _ _)
  cases back with
  | false => exact h _ _
  | true => exact (mapTwo Shift.form (Translation.andEq a b d) (.refl d)).eqTrans (Action.connective .shift 1 (by decide) (by decide) _ _ _)

def readEx (back : Bool) (w d a : Term n) :
    Proof Δ (.eq (Scope.formula back w d (cons (.numeral 3) a))
      (existsCode (Scope.formula back w (.unary .succ d) a))) := by
  have h := fun (t j : Term n) => (formMove (Δ := Δ) j t (TupleSyntax.exEq a j)).eqTrans
    (Action.binder _ 4 (by decide) _ _)
  cases back with
  | false => exact h _ _
  | true => exact (mapTwo Shift.form (Translation.exEq a d) (.refl d)).eqTrans (Action.binder .shift 4 (by decide) _ _)

def negativeStep (back : Bool) (g : Term n)
    (h : Proof Δ (Scope.correct (!back) w
      (negCtx g (Scope.formula back w d a) (Scope.formula (!back) w d a)) d a p)) :
    Proof Δ (Scope.correct back w g d (cons .one a)
      (negCode (Descent.room (baseWidth w) d) g (Scope.formula back w d a) (Scope.formula (!back) w d a) p)) := by
  unfold Scope.correct at h
  rw [Bool.not_not] at h
  exact invCast (readNeg _ _ _ _) (readNeg _ _ _ _) (negative h)

def andStep (back : Bool) (g : Term n)
    (l : Proof Δ (Scope.correct back w (andCtx g (Scope.formula back w d a) (Scope.formula back w d b))
      d a p))
    (r : Proof Δ (Scope.correct back w (andCtx g (Scope.formula back w d a) (Scope.formula back w d b))
      d b q)) :
    Proof Δ (Scope.correct back w g d (split (.numeral 2) a b)
      (andCode (Descent.room (baseWidth w) d) g (Scope.formula back w d a) (Scope.formula (!back) w d a)
        (Scope.formula back w d b) (Scope.formula (!back) w d b) p q)) :=
  invCast (readAnd _ _ _ _ _) (readAnd _ _ _ _ _) (conjunction l r)

def exStep (back : Bool) (g d : Term n)
    (h : Proof Δ (Scope.correct back w (exCtx g (Scope.formula back w (.unary .succ d) a))
      (.unary .succ d) a p)) :
    Proof Δ (Scope.correct back w g d (cons (.numeral 3) a)
      (exCode (Descent.room (baseWidth w) d) g (Scope.formula back w (.unary .succ d) a)
        (Scope.formula (!back) w (.unary .succ d) a) p)) :=
  invCast (readEx _ _ _ _) (readEx _ _ _ _)
    (existential (widthCast (addSucc (baseWidth w) d).symmEq h))


end RootFold
end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path
