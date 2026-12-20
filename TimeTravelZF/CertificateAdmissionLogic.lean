import TimeTravelZF.CertificatePolicyAugment

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open TreeScan.Travel.Inputs
open TreeScan.Travel.Funding (required)
open Archive.Links (sourceF)
open Pattern (eval numeralEval)
open JournalCode (lessOk selectOk twoOk)
open GateCode (less select lessEq selectEq)
variable {Δ : List (Formula 2)} {ρ : Fin 2 → Nat} {x y : Term 2} {a b : Program 1}

def litP (f : Program 1) : Term 2 := .numeral (program f)
def compareP (x y : Term 2) :=
  less x y (litP (constNat 1 0)) (less y x (litP (constNat 1 0)) (litP (constNat 1 1)))
def meetP (x y : Term 2) := select 1 x y (litP (constNat 1 0))

def compareOk (u : Proof Δ (symbolOk .one x)) (v : Proof Δ (symbolOk .one y)) :
    Proof Δ (symbolOk .one (compareP x y)) :=
  lessOk u v (fixedSymbol _) (lessOk v u (fixedSymbol _) (fixedSymbol _))

def meetOk (u : Proof Δ (symbolOk .one x)) (v : Proof Δ (symbolOk .one y)) :
    Proof Δ (symbolOk .one (meetP x y)) :=
  selectOk 1 u v (fixedSymbol _)

theorem litEq (ρ : Fin 2 → Nat) (f : Program 1) : eval ρ (litP f) = program f :=
  numeralEval _ _

theorem compareEq (u : eval ρ x = program a) (v : eval ρ y = program b) :
    eval ρ (compareP x y) = program (equalP a b) :=
  lessEq u v (litEq _ _) (lessEq v u (litEq _ _) (litEq _ _))

theorem meetEq (u : eval ρ x = program a) (v : eval ρ y = program b) :
    eval ρ (meetP x y) = program (andP a b) :=
  selectEq u v (litEq _ _)

def lowerP (x y : Term 2) := compareP
  (PathCode.binary (.numeral (program .add)) y (PathCode.binary (.numeral (program .sub)) x y)) x

def lowerOk (u : Proof Δ (symbolOk .one x)) (v : Proof Δ (symbolOk .one y)) :
    Proof Δ (symbolOk .one (lowerP x y)) :=
  compareOk (twoOk (fixedSymbol .add) v (twoOk (fixedSymbol .sub) u v)) u

theorem lowerEq {s t : Term 1} (u : eval ρ x = program (Test.term s))
    (v : eval ρ y = program (Test.term t)) :
    eval ρ (lowerP x y) = program (Test.code (Internal.lower s t)) :=
  compareEq (PathCode.binaryEq (f := .add) (numeralEval _ _) v
    (PathCode.binaryEq (f := .sub) (numeralEval _ _) u v)) u

end TimeTravelZF.Arithmetic.Certificate.Admission
