import TimeTravelZF.CertificateFoldFrame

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

namespace Machine
open TreeScan.Travel (pair)
open Atomic (hd tl lhsAt rhsAt tag)
open Script.Scan (scopeValue)
open Bounds (inForm)
variable {r s k : Term n}

def atAnd (h : Frame Δ back r p q w g d x y (split (.numeral 2) a b) i) :
    Proof Δ (goal back r p q w g d x y (split (.numeral 2) a b)) := by
  have l := pairFields.left (Γ := Δ) a b
  have t := pairFields.right (Γ := Δ) a b
  have e := (down back h.fields l t .zero).eqTrans (thirdCase _ _ _ _)
  have f := (down back h.fields l t .one).eqTrans (thirdCase _ _ _ _)
  have u := e.eqTrans (mapTwo .pairCode (zeroBranch _ _) (.refl _))
  have v := f.eqTrans (mapTwo .pairCode (succBranch _ _ _) (.refl _))
  have ok := Bounds.splitAt (Bounds.andArity a b) h.ok
  have left := h.useChild back h.left u (Translation.lhsLt _ _ _) ok.conjLeft
  have right := h.useChild back h.right v (Translation.rhsLt _ _ _) ok.conjRight
  have z := (upEq back h.fields l t p q).eqTrans (thirdCase _ _ _ _)
  exact invCode z (andStep back g left right)

def formulaMove (back : Bool) (d x y : Term n) (h : Proof Δ (.eq a b)) :
    Proof Δ (.eq (formula back d x y a) (formula back d x y b)) := by
  cases back with
  | false => exact formMove _ _ (mapTwo Projected.formP h (.refl _))
  | true => exact formMove _ _ (formMove _ _ (mapTwo Projected.formP h (.refl _)))

def change (h : Frame Δ back r p q w g d x y a i) (eq : Proof Δ (.eq a b))
    (k : Case back r p q w g d x y b i) :
    Proof Δ (goal back r p q w g d x y a) :=
  invCast (formulaMove _ _ _ _ eq) (formulaMove _ _ _ _ eq) (k (h.move eq))

end Machine

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path