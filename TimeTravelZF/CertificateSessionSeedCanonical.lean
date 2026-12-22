import TimeTravelZF.CertificateSessionSeedSigned

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDescent
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}

open Descent (normalize give take source depth keyEq bump bumpNext bumpZero)
open TreeScan.Travel (fst pair)
set_option maxHeartbeats 550000


namespace Canonical
open Bounds (rowStep val field leftField rightField oneChild fstAt sndAt)
open Translation (lhsLt rhsLt)

def tag (i : Nat) (p : Program 2) := nodeCode.apply₂ (constNat 2 i) p
def fork (i : Nat) := tag i (pairCode.apply₂ (val leftField) (val rightField))
def terms := [tag 0 field,tag 1 (.zero 2),tag 2 (val field),fork 3,fork 4]
def term := course (rowStep terms)
def atomPair := pairCode.apply₂ (term.apply₁ leftField) (term.apply₁ rightField)
def atoms := [tag 0 atomPair,tag 1 atomPair]
def atom := course (rowStep atoms)
def forms := [tag 0 (atom.apply₁ field),tag 1 (val field),fork 2,tag 3 (val field)]
def form := course (rowStep forms)

def tagged {ρ : Fin 2 → Term n} (i : Nat) {p : Program 2}
    (e : Proof Δ (.eq (.app p ρ) x)) :
    Proof Δ (.eq (.app (tag i p) ρ) (cons (.numeral i) x)) :=
  binaryComp .nodeCode _ _ ρ (constantAt i ρ) e

def leaf (x : Term n) : Proof Δ (.eq (.unary term (cons .zero x)) (cons .zero x)) :=
  Bounds.branch terms 0 x (tagged 0 (MP.right (root _ _)))

def literal (e : Proof Δ (.eq x .zero)) :
    Proof Δ (.eq (.unary term (cons .one x)) (cons .one x)) :=
  Bounds.branch terms 1 x (tagged 1 ((Proof.equation (.zero _)).eqTrans e.symmEq))

def next (e : Proof Δ (.eq (.unary term x) x)) :
    Proof Δ (.eq (.unary term (cons (.numeral 2) x)) (cons (.numeral 2) x)) :=
  Bounds.branch terms 2 x (tagged 2 ((oneChild _ _ _).eqTrans e))

def children (s : Program 2) (i : Nat)
    (l : Proof Δ (.eq (.unary (course s) x) x)) (r : Proof Δ (.eq (.unary (course s) y) y)) :
    let z := Translation.split (.numeral i) x y
    Proof Δ (reads s (fork i) z z) := by
  let z := Translation.split (.numeral i) x y
  let ρ := atRow s z
  have h := root (Δ := Δ) s z
  have t := tableAt (Δ := Δ) s z
  have a := ternaryComp .readTable _ _ _ ρ h t (fstAt s (.numeral i) x y)
  have b := ternaryComp .readTable _ _ _ ρ h t (sndAt s (.numeral i) x y)
  exact tagged i (binaryComp .pairCode _ _ ρ
    ((a.eqTrans (TreeScan.readBelow s ((lhsLt _ x y).symmEq.eqTrans (addComm _ _)))).eqTrans l)
    ((b.eqTrans (TreeScan.readBelow s ((rhsLt _ x y).symmEq.eqTrans (addComm _ _)))).eqTrans r))

def relation (s : Program 2) (i : Nat)
    (l : Proof Δ (.eq (.unary term x) x)) (r : Proof Δ (.eq (.unary term y) y)) :
    let z := Translation.split (.numeral i) x y
    Proof Δ (reads s (tag i atomPair) z z) :=
  tagged i (binaryComp .pairCode _ _ _
    ((unaryComp term _ _ (fstAt s _ x y)).eqTrans l)
    ((unaryComp term _ _ (sndAt s _ x y)).eqTrans r))

def atomic (e : Proof Δ (.eq (.unary atom x) x)) :
    Proof Δ (.eq (.unary form (cons .zero x)) (cons .zero x)) :=
  Bounds.branch forms 0 x (tagged 0 ((unaryComp atom _ _ (MP.right (root _ _))).eqTrans e))

def negative (e : Proof Δ (.eq (.unary form x) x)) :
    Proof Δ (.eq (.unary form (cons .one x)) (cons .one x)) :=
  Bounds.branch forms 1 x (tagged 1 ((oneChild _ _ _).eqTrans e))

def binder (e : Proof Δ (.eq (.unary form x) x)) :
    Proof Δ (.eq (.unary form (cons (.numeral 3) x)) (cons (.numeral 3) x)) :=
  Bounds.branch forms 3 x (tagged 3 ((oneChild _ _ _).eqTrans e))

end Canonical
end TimeTravelZF.Arithmetic.Certificate.SeedDescent
