import TimeTravelZF.CertificatePathTermCases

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

def accepted (w g x y p : Term n) :=
  Formula.conj (expression w x) (.conj (expression w y) (checked p w g (equals x y)))

def extract (h : Proof Δ (accepted w g x y p)) : Equality Δ w g x y :=
  ⟨h.conjLeft,h.conjRight.conjLeft,⟨p,h.conjRight.conjRight⟩⟩

def Equality.accept (h : Equality Δ w g x y) : Proof Δ (accepted w g x y h.proof.code) :=
  .conjIntro h.left (.conjIntro h.right h.proof.check)

def changeCode (e : Proof Δ (.eq q p)) (h : Proof Δ (accepted w g x y p)) :
    Proof Δ (accepted w g x y q) :=
  .conjIntro h.conjLeft (.conjIntro h.conjRight.conjLeft
    ((mapOne (course Base.proofStep) e).eqTrans h.conjRight.conjRight))

def changeEnds (l : Proof Δ (.eq u x)) (r : Proof Δ (.eq v y)) (h : Proof Δ (accepted w g x y p)) :
    Proof Δ (accepted w g u v p) :=
  ((extract h).cast l r).accept

def claim (back : Bool) (w g d x y a p : Term n) :=
  accepted (Descent.room w d) g (readTerm back d x y a) (readTerm (!back) d x y a) p

def variableChecked (back : Bool) (i : Term n) (ctx : Proof Δ (envOk (Descent.room w d) g))
    (l : Proof Δ (expression w x)) (r : Proof Δ (expression w y)) :
    Proof Δ (claim back w g d x y (ref i) (.app (Generator.machine back) (Generator.args w g d i x y))) := by
  have s := validAt d i l r
  have h := Generator.run back d i l r ctx
  rw [varGoal] at h
  cases back with
  | false => exact .conjIntro s.conjLeft (.conjIntro s.conjRight h)
  | true => exact .conjIntro s.conjRight (.conjIntro s.conjLeft h)

def zeroProof (w g : Term n) := row w g (equals zeroCode zeroCode) 13 .zero

def zeroChecked (back : Bool) (x y : Term n) (ctx : Proof Δ (envOk (Descent.room w d) g)) :
    Proof Δ (claim back w g d x y (cons .one .zero) (zeroProof (Descent.room w d) g)) := by
  have h := literalOk (Δ := Δ) (Descent.room w d)
  exact changeEnds (zeroRead _ _ _ _) (zeroRead _ _ _ _)
    (.conjIntro h (.conjIntro h (reflRow ctx h)))

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path