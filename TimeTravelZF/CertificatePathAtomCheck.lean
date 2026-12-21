import TimeTravelZF.CertificatePathAtomMachine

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

open Bounds (inAtom inTerm)

def proofAt (f back : Bool) (w g d x y a b : Term n) :=
  Term.app (machine f) (args (Descent.room w d) g (readTerm back d x y a) (readTerm (!back) d x y a)
    (Traverse.emit back w g d x y a) (readTerm back d x y b) (readTerm (!back) d x y b)
    (Traverse.emit back w g d x y b))

def tag (f : Bool) : Term n := if f then .one else .zero

def readEq (f back : Bool) (d x y a b : Term n) :
    Proof Δ (.eq (atom back d x y (split (tag f) a b))
      (relation f (readTerm back d x y a) (readTerm back d x y b))) := by
  cases f with
  | false => exact equalRead _ _ _ _ _ _
  | true => exact lessRead _ _ _ _ _ _

def children (f : Bool) (h : Proof Δ (inAtom i (split (tag f) a b))) :
    Proof Δ (.conj (inTerm i a) (inTerm i b)) := by
  cases f with
  | false => exact Bounds.splitAt (Bounds.sameArity a b) h
  | true => exact Bounds.splitAt (Bounds.lessArity a b) h

def verify (f back : Bool) (ctx : Proof Δ (envOk (Descent.room w d) g))
    (l : Proof Δ (expression w x)) (r : Proof Δ (expression w y))
    (h : Proof Δ (inAtom i (split (tag f) a b))) :
    Proof Δ (transfer (Descent.room w d) g (atom back d x y (split (tag f) a b))
      (atom (!back) d x y (split (tag f) a b)) (proofAt f back w g d x y a b)) := by
  have both := children f h
  have u := Traverse.certify back ctx l r both.conjLeft
  have v := Traverse.certify back ctx l r both.conjRight
  exact retarget (readEq f _ _ _ _ _ _) (readEq f _ _ _ _ _ _) (run f ctx u v)

end Atomic

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path