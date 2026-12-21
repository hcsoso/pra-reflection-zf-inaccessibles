import TimeTravelZF.CertificatePathValidity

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

structure Equality (Δ : List (Formula n)) (w g x y : Term n) where
  left : Proof Δ (expression w x)
  right : Proof Δ (expression w y)
  proof : Row Δ w g (equals x y)

def Equality.cast (s : Equality Δ w g x y) (l : Proof Δ (.eq u x)) (r : Proof Δ (.eq v y)) :
    Equality Δ w g u v :=
  ⟨moveExpr l s.left, moveExpr r s.right, s.proof.cast (pairMove 1 l.symmEq r.symmEq)⟩

def Equality.succ (ctx : Proof Δ (envOk w g)) (s : Equality Δ w g x y) :
    Equality Δ w g (unary .succ x) (unary .succ y) :=
  ⟨appOne _ s.left, appOne _ s.right, unaryRow _ ctx s.left s.right s.proof⟩

def Equality.combine (f : Program 2) (ctx : Proof Δ (envOk w g))
    (s : Equality Δ w g x y) (r : Equality Δ w g u v) :
    Equality Δ w g (bin (program f) x u) (bin (program f) y v) :=
  ⟨appTwo f s.left r.left, appTwo f s.right r.right,
    binaryRow f ctx s.left s.right r.left r.right s.proof r.proof⟩

def Output (Δ : List (Formula n)) (back : Bool) (w g d x y a : Term n) :=
  Equality Δ (Descent.room w d) g (readTerm back d x y a) (readTerm (!back) d x y a)

variable {back : Bool}

def start (back : Bool) (i : Term n) (ctx : Proof Δ (envOk (Descent.room w d) g))
    (l : Proof Δ (expression w x)) (r : Proof Δ (expression w y)) :
    Output Δ back w g d x y (ref i) := by
  have s := validAt d i l r
  have h := Generator.run back d i l r ctx
  rw [varGoal] at h
  cases back with
  | false => exact ⟨s.conjLeft,s.conjRight,⟨_,h⟩⟩
  | true => exact ⟨s.conjRight,s.conjLeft,⟨_,h⟩⟩

def empty (back : Bool) (x y : Term n) (ctx : Proof Δ (envOk (Descent.room w d) g)) :
    Output Δ back w g d x y (cons .one .zero) := by
  have h := literalOk (Δ := Δ) (Descent.room w d)
  have s : Equality Δ (Descent.room w d) g zeroCode zeroCode := ⟨h,h,⟨_,reflRow ctx h⟩⟩
  exact s.cast (zeroRead _ _ _ _) (zeroRead _ _ _ _)

def successor (ctx : Proof Δ (envOk (Descent.room w d) g)) (s : Output Δ back w g d x y a) :
    Output Δ back w g d x y (cons (.numeral 2) a) :=
  (Equality.succ ctx s).cast (succRead _ _ _ _ _) (succRead _ _ _ _ _)

def join (f : Program 2) (ctx : Proof Δ (envOk (Descent.room w d) g))
    (s : Output Δ back w g d x y a) (r : Output Δ back w g d x y b)
    (e : ∀ j, Proof Δ (.eq (TupleSyntax.arithmetic t j)
      (bin (program f) (TupleSyntax.arithmetic a j) (TupleSyntax.arithmetic b j)))) :
    Output Δ back w g d x y t :=
  (Equality.combine f ctx s r).cast (binaryRead _ _ _ _ _ _ _ f e) (binaryRead _ _ _ _ _ _ _ f e)

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path