import TimeTravelZF.CertificatePathStable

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

def projected (i d t : Term n) :=
  Action.term (.inst t) d (TupleSyntax.arithmetic (cons .zero i) d)

def rootRead (i t : Term n) : Proof Δ (.eq (projected i .zero t) (component i t)) := by
  have e := (TupleSyntax.freeEq (Δ := Δ) i .zero (zeroSub i)).eqTrans
    (mapTwo read (subZero i) (.refl _))
  exact (Template.Root.congr (.inst t) .zero e).eqTrans
    ((moveRead i .zero t).eqTrans (componentMove i (Walk.raisedZero t)))

def suspended (i x y : Term n) :=
  Action.term (.inst x) .zero (projected i .one y)

def newest (x y : Term n) : Proof Δ (.eq (suspended .zero x y) x) := by
  have l := TupleSyntax.localEq (Δ := Δ) (a := .zero) .zero .one (subZero .one)
  have h : Proof Δ (.eq (projected .zero .one y) (Walk.var 0)) :=
    (Template.Root.congr (.inst y) .one l).eqTrans (Walk.substVar 0 1 y)
  exact (Template.Root.congr (.inst x) .zero h).eqTrans
    ((Walk.substVar 0 0 x).eqTrans (Walk.raisedZero x))

def previousRead (v : Admissible Δ σ w) (i : Term n) :
    Proof Δ (.eq (suspended (.unary .succ i) (σ 0 0) (σ 0 1)) (component i (σ 0 1))) := by
  have h := TupleSyntax.freeEq (Δ := Δ) (.unary .succ i) .one
    ((subBoth .zero i).eqTrans (zeroSub i))
  have p := h.eqTrans (mapTwo read ((subBoth i .zero).eqTrans (subZero i)) (.refl _))
  have q : Proof Δ (.eq (Walk.raised 1 (σ 0 1)) (σ 1 1)) :=
    Template.Standard.raiseExpr v.stable 1 (.var 1)
  have e := (Template.Root.congr (.inst (σ 0 1)) .one p).eqTrans
    ((moveRead i .one _).eqTrans (componentMove i q))
  exact (Template.Root.congr (.inst (σ 0 0)) .zero e).eqTrans
    (componentInst i (v.stable.subst 0 0 (by decide) 1 _))

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path