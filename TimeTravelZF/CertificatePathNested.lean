import TimeTravelZF.CertificatePathActionSlots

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

def inside (i d x y : Term n) :=
  Action.term (.inst x) d (projected i (.unary .succ d) y)

def forwardEq (i d x y : Term n) :=
  equals (projected i d (packed x y)) (inside i d x y)

def projectMove (d t : Term n) (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (projected x d t) (projected y d t)) :=
  Template.Root.congr (.inst t) d
    (mapTwo Projected.termP (mapTwo .nodeCode (.refl _) e) (.refl _))

def projectLow (t : Term n) (l : Proof Δ (lower d (.unary .succ i))) :
    Proof Δ (.eq (projected i d t) (ref i)) :=
  (Template.Root.congr (.inst t) d (TupleSyntax.localEq i d (Recover.pos l))).eqTrans
    (Instancing.substLow t l)

def insideLow (x y : Term n) (l : Proof Δ (lower d (.unary .succ i))) :
    Proof Δ (.eq (inside i d x y) (ref i)) :=
  (Template.Root.congr (.inst x) d (projectLow y (extendBound (Fusion.nextBound d) l))).eqTrans
    (Instancing.substLow x l)

def insideAt (d x y : Term n) :
    Proof Δ (.eq (inside d d x y) (raised d x)) :=
  (Template.Root.congr (.inst x) d (projectLow y (withinFromSub (diffSelf _)))).eqTrans
    (Instancing.substSame x d)

def projectPlus (d j t : Term n) :
    Proof Δ (.eq (projected (.binary .add d j) d t) (component j (raised d t))) := by
  have h : Proof Δ (lower (.binary .add d j) d) := withinOf (.refl _)
  have e := (TupleSyntax.freeEq _ _ (Recover.small h)).eqTrans
    (mapTwo read (cancelFirst d j) (.refl _))
  exact (Template.Root.congr (.inst t) d e).eqTrans (moveRead _ _ _)

def insidePlus (d j x : Term n) (h : Proof Δ (expression w y)) :
    Proof Δ (.eq (inside (.binary .add d (.unary .succ j)) d x y) (component j (raised d y))) := by
  have e := (addSucc (Δ := Δ) d j).eqTrans (succAdd d j).symmEq
  have l := (projectMove (.unary .succ d) y e).eqTrans (projectPlus _ _ _)
  exact (Template.Root.congr (.inst x) d l).eqTrans
    (componentInst j (Fusion.cancel x (withinFromSub (diffSelf _)) h))

def insideZero (d x y : Term n) :
    Proof Δ (.eq (inside (.binary .add d .zero) d x y) (raised d x)) :=
  (Template.Root.congr (.inst x) d (projectMove _ _ (addZero d))).eqTrans (insideAt d x y)

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path