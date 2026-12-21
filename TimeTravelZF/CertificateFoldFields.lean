import TimeTravelZF.CertificateFoldEngine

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

def pack (w g d x y a i s : Term n) :=
  pair a (pair s (pair i (Traverse.pack w g d x y)))

def state (r : Term n) := snd (snd (snd r))
def W₀ (r : Term n) := Traverse.base (state r)
def G₀ (r : Term n) := Traverse.context (state r)
def D₀ (r : Term n) := Traverse.depth (state r)
def X₀ (r : Term n) := Traverse.firstArg (state r)
def Y₀ (r : Term n) := Traverse.lastArg (state r)
def I₀ (r : Term n) := fst (snd (snd r))
def S₀ (r : Term n) := fst (snd r)

structure Fields (Δ : List (Formula n)) (r w g d x y a i s : Term n) where
  width : Proof Δ (.eq (W₀ r) w)
  context : Proof Δ (.eq (G₀ r) g)
  depth : Proof Δ (.eq (D₀ r) d)
  witness : Proof Δ (.eq (X₀ r) x)
  tuple : Proof Δ (.eq (Y₀ r) y)
  source : Proof Δ (.eq (fst r) a)
  bound : Proof Δ (.eq (I₀ r) i)
  sign : Proof Δ (.eq (S₀ r) s)

def Fields.refl (r : Term n) :
    Fields Δ r (W₀ r) (G₀ r) (D₀ r) (X₀ r) (Y₀ r) (fst r) (I₀ r) (S₀ r) :=
  ⟨.refl _,.refl _,.refl _,.refl _,.refl _,.refl _,.refl _,.refl _⟩

def Fields.map {Γ : List (Formula n)} (h : Fields Δ r w g d x y a i s)
    (f : ∀ {A}, Proof Δ A → Proof Γ A) : Fields Γ r w g d x y a i s :=
  ⟨f h.width,f h.context,f h.depth,f h.witness,f h.tuple,f h.source,f h.bound,f h.sign⟩

def Fields.atSource (h : Fields Δ r w g d x y a i s) (eq : Proof Δ (.eq a b)) :
    Fields Δ r w g d x y b i s := { h with source := h.source.eqTrans eq }

def Fields.atSign (h : Fields Δ r w g d x y a i s) (eq : Proof Δ (.eq s t)) :
    Fields Δ r w g d x y a i t := { h with sign := h.sign.eqTrans eq }

def unpack (h : Proof Δ (.eq r (pack w g d x y a i s))) : Fields Δ r w g d x y a i s := by
  let e := Traverse.pack w g d x y
  have u := (mapOne .rightCode h).eqTrans (pairFields.right a (pair s (pair i e)))
  have v := (mapOne .rightCode u).eqTrans (pairFields.right s (pair i e))
  have k := (mapOne .rightCode v).eqTrans (pairFields.right i e)
  have l := (mapOne .leftCode k).eqTrans (pairFields.left (pair w g) (pair d (pair x y)))
  have b := (mapOne .rightCode k).eqTrans (pairFields.right (pair w g) (pair d (pair x y)))
  have t := (mapOne .rightCode b).eqTrans (pairFields.right d (pair x y))
  exact ⟨(mapOne .leftCode l).eqTrans (pairFields.left _ _),
    (mapOne .rightCode l).eqTrans (pairFields.right _ _),
    (mapOne .leftCode b).eqTrans (pairFields.left _ _),
    (mapOne .leftCode t).eqTrans (pairFields.left _ _),
    (mapOne .rightCode t).eqTrans (pairFields.right _ _),
    (mapOne .leftCode h).eqTrans (pairFields.left _ _),
    (mapOne .leftCode v).eqTrans (pairFields.left _ _),
    (mapOne .leftCode u).eqTrans (pairFields.left _ _)⟩

end Machine

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path