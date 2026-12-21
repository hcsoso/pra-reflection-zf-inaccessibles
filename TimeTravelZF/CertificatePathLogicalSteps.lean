import TimeTravelZF.CertificatePathLogicalRead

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

def correct (back : Bool) (w g d x y a p : Term n) :=
  invariant (Descent.room w d) g (formula back d x y a) (formula (!back) d x y a) p

def negativeStep (back : Bool) (g : Term n)
    (h : Proof Δ (correct (!back) w
      (negCtx g (formula back d x y a) (formula (!back) d x y a)) d x y a p)) :
    Proof Δ (correct back w g d x y (cons .one a)
      (negCode (Descent.room w d) g (formula back d x y a) (formula (!back) d x y a) p)) := by
  unfold correct at h
  rw [Bool.not_not] at h
  exact invCast (readNeg _ _ _ _ _) (readNeg _ _ _ _ _) (negative h)

def andStep (back : Bool) (g : Term n)
    (l : Proof Δ (correct back w (andCtx g (formula back d x y a) (formula back d x y b))
      d x y a p))
    (r : Proof Δ (correct back w (andCtx g (formula back d x y a) (formula back d x y b))
      d x y b q)) :
    Proof Δ (correct back w g d x y (split (.numeral 2) a b)
      (andCode (Descent.room w d) g (formula back d x y a) (formula (!back) d x y a)
        (formula back d x y b) (formula (!back) d x y b) p q)) :=
  invCast (readAnd _ _ _ _ _ _) (readAnd _ _ _ _ _ _) (conjunction l r)

def exStep (back : Bool) (g d : Term n)
    (h : Proof Δ (correct back w (exCtx g (formula back (.unary .succ d) x y a))
      (.unary .succ d) x y a p)) :
    Proof Δ (correct back w g d x y (cons (.numeral 3) a)
      (exCode (Descent.room w d) g (formula back (.unary .succ d) x y a)
        (formula (!back) (.unary .succ d) x y a) p)) :=
  invCast (readEx _ _ _ _ _) (readEx _ _ _ _ _)
    (existential (widthCast (addSucc w d).symmEq h))

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path