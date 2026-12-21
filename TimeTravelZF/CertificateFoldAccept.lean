import TimeTravelZF.CertificateFoldCondition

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

def valid (r p : Term n) := Formula.eq (.binary accept r p) .one

theorem testFree : QuantifierFree testTemplate := PRA.Specialize.free _ free

def decode (h : Fields Δ r w g d x y a i s) (v : Proof Δ (valid r p)) :
    Proof Δ (condition w g d x y a i s p) := by
  have u := (Test.correct (Scan.slots r p) testFree).take v
  rw [testSub] at u
  have q := AnswerCode.Route.Compiler.transport free (argumentsEq h p) u
  rw [specialized] at q
  exact q

def encode (h : Proof Δ (condition (W₀ r) (G₀ r) (D₀ r) (X₀ r) (Y₀ r) (fst r) (I₀ r) (S₀ r) p)) :
    Proof Δ (valid r p) := by
  refine (Test.correct (Scan.slots r p) testFree).give ?_
  rw [testSub,projectedInputs,specialized]
  exact h

def recover (back : Bool) (h : Fields Δ r w g d x y a i (tag back)) (v : Proof Δ (valid r p))
    (l : Proof Δ (expression w x)) (u : Proof Δ (expression w y)) (ok : Proof Δ (inForm i a)) :
    Proof Δ (Logic.correct back w g d x y a p) := by
  have k := (((decode h v).impElim l).impElim u).impElim ok
  cases back with
  | false => exact k.conjLeft.impElim (.refl _)
  | true => exact k.conjRight.impElim (.refl _)

end Machine

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path