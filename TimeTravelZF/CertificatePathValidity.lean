import TimeTravelZF.CertificatePathEndpoints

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

def validPair (d x y i w : Term n) :=
  Formula.conj (expression (Descent.room w d) (projected i d (packed x y)))
    (expression (Descent.room w d) (inside i d x y))

def validPlus (d j : Term n) (l : Proof Δ (expression w x)) (r : Proof Δ (expression w y)) :
    Proof Δ (validPair d x y (.binary .add d j) w) := by
  refine .conjIntro (moveExpr (projectPlus _ _ _) (componentOk _
    (Instancing.raiseOk _ _ (appTwo .pairCode l r)))) ?_
  refine casesOf (zeroCases j) ?_ ?_
  · have h : Proof (.eq j .zero :: Δ) (.eq j .zero) := assumeEq
    have e := Template.Root.congr (.inst x) d (projectMove (.unary .succ d) y (mapTwo .add (.refl d) h))
    exact moveExpr (e.eqTrans (insideZero _ _ _)) (Instancing.raiseOk x d (PRA.under _ l))
  · have h : Proof (.eq j (.unary .succ (.unary .pred j)) :: Δ)
        (.eq j (.unary .succ (.unary .pred j))) := assumeEq
    have e := Template.Root.congr (.inst x) d (projectMove (.unary .succ d) y (mapTwo .add (.refl d) h))
    exact moveExpr (e.eqTrans (insidePlus _ _ _ (PRA.under _ r)))
      (componentOk _ (Instancing.raiseOk y d (PRA.under _ r)))

def validAt (d i : Term n) (l : Proof Δ (expression w x)) (r : Proof Δ (expression w y)) :
    Proof Δ (validPair d x y i w) := by
  refine casesOf (Internal.compare i d) ?_ ?_
  · have h : Proof (lower i d :: Δ) (lower i d) := assumeEq
    have s := validPlus d (.binary .sub i d) (PRA.under (lower i d) l) (PRA.under _ r)
    exact .conjIntro (moveExpr (projectMove _ _ h.symmEq) s.conjLeft)
      (moveExpr (Template.Root.congr (.inst x) d (projectMove _ _ h.symmEq)) s.conjRight)
  · have h : Proof (upper i d :: Δ) (lower d (.unary .succ i)) := PairRange.strictBound assumeEq
    have ok := variableOk (extendBound (withinOf (addComm d w)) h)
    exact .conjIntro (moveExpr (projectLow _ h) ok) (moveExpr (insideLow _ _ h) ok)

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path