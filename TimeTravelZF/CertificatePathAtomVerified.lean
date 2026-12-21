import TimeTravelZF.CertificatePathAtomTags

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

namespace Atomic
open Bounds (inAtom)
open Script.Scan (needLive)
open ArityProgram (atomArity)

def emit (back : Bool) (w g d x y a : Term n) := Term.ternary .ifZero (hd a)
  (proofAt false back w g d x y (lhsAt a) (rhsAt a))
  (proofAt true back w g d x y (lhsAt a) (rhsAt a))

def certify (back : Bool) (ctx : Proof Δ (envOk (Descent.room w d) g))
    (l : Proof Δ (expression w x)) (r : Proof Δ (expression w y)) (h : Proof Δ (inAtom i a)) :
    Proof Δ (transfer (Descent.room w d) g (atom back d x y a) (atom (!back) d x y a)
      (emit back w g d x y a)) := by
  refine casesOf (tagLimit h) ?_ ?_
  · have z : Proof (.eq (hd a) .zero :: Δ) (.eq (hd a) .zero) := assumeEq
    exact recode ((mapThree .ifZero z (.refl _) (.refl _)).eqTrans (zeroBranch _ _))
      (verifyBranch false back (PRA.under _ ctx) (PRA.under _ l) (PRA.under _ r) (PRA.under _ h) z)
  · have z : Proof (.eq (hd a) .one :: Δ) (.eq (hd a) .one) := assumeEq
    exact recode ((mapThree .ifZero z (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
      (verifyBranch true back (PRA.under _ ctx) (PRA.under _ l) (PRA.under _ r) (PRA.under _ h) z)

def asFormula (back : Bool) (d x y a : Term n) :
    Proof Δ (.eq (formula back d x y (cons .zero a)) (atom back d x y a)) := by
  cases back with
  | false => exact formMove _ _ (TupleSyntax.atomEq _ _)
  | true => exact formMove _ _ (formMove _ _ (TupleSyntax.atomEq _ _))

def baseCase (back : Bool) (ctx : Proof Δ (envOk (Descent.room w d) g))
    (l : Proof Δ (expression w x)) (r : Proof Δ (expression w y))
    (h : Proof Δ (Bounds.inForm i (cons .zero a))) :
    Proof Δ (transfer (Descent.room w d) g (formula back d x y (cons .zero a))
      (formula (!back) d x y (cons .zero a)) (emit back w g d x y a)) :=
  retarget (asFormula _ _ _ _ _) (asFormula _ _ _ _ _)
    (certify back ctx l r (Bounds.transport (Bounds.atomicArity a) h))

end Atomic

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path