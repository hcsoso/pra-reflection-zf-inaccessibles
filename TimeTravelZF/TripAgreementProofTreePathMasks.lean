import TimeTravelZF.TripAgreementProofTreePathInduction

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Path
open PairRange

open Commute (delta deltaIntro deltaElim)

/-- A pair consumes both child computations. A binder consumes one.
Any other constructor discards both, even for arbitrary lookup results. -/
def pick (d a b : Term n) := Term.ternary .ifZero d a b
def firstChild (i j k a z : Term n) := pick i a (pick j a (pick k a z))
def secondChild (i b z : Term n) := pick i b z
def gap (f : Term n) (j : Nat) := delta (hd f) (.numeral j)
def useLeft (f a : Term n) := firstChild (gap f 9) (gap f 10) (gap f 11) a .zero
def useRight (f b : Term n) := secondChild (gap f 9) b .zero

def yes (e : Proof Δ (.eq x y)) (a b : Term n) :
    Proof Δ (.eq (pick (delta x y) a b) a) :=
  (mapThree .ifZero (deltaIntro e) (.refl a) (.refl b)).eqTrans (zeroBranch a b)

def no (e : Proof Δ (Formula.eq x y).neg) (a b : Term n) :
    Proof Δ (.eq (pick (delta x y) a b) b) := by
  have nz : Proof Δ (nonzeroTerm (delta x y)) :=
    .impIntro (.impElim (PRA.under _ e) (deltaElim assumeEq))
  exact (mapThree .ifZero (.impElim (zeroCases _) nz) (.refl a) (.refl b)).eqTrans
    (succBranch _ _ _)

def miss {i j : Nat} (e : Proof Δ (.eq (hd f) (.numeral i))) (ne : i ≠ j) :
    Proof Δ (Formula.eq (hd f) (.numeral j)).neg :=
  .impIntro (.impElim (Anchor.distinct i j ne) ((PRA.under _ e).symmEq.eqTrans assumeEq))

def children (f a b u w : Term n) :=
  Formula.conj (.eq (useLeft f a) u) (.eq (useRight f b) w)

def paired (e : Proof Δ (.eq (hd f) (.numeral 9))) (a b : Term n) :
    Proof Δ (children f a b a b) :=
  .conjIntro (yes e _ _) (yes e _ _)

def obj (e : Proof Δ (.eq (hd f) (.numeral 10))) (a b : Term n) :
    Proof Δ (children f a b a .zero) :=
  .conjIntro ((no (miss (j := 9) e (by decide)) _ _).eqTrans (yes e _ _))
    (no (miss (j := 9) e (by decide)) _ _)

def num (e : Proof Δ (.eq (hd f) (.numeral 11))) (a b : Term n) :
    Proof Δ (children f a b a .zero) :=
  .conjIntro ((no (miss (j := 9) e (by decide)) _ _).eqTrans
    ((no (miss (j := 10) e (by decide)) _ _).eqTrans (yes e _ _)))
    (no (miss (j := 9) e (by decide)) _ _)

def terminal (e : Proof Δ (Cert.terminalTag f)) (a b : Term n) :
    Proof Δ (children f a b .zero .zero) :=
  .conjIntro ((no (.conjLeft e) _ _).eqTrans
    ((no (.conjLeft (.conjRight e)) _ _).eqTrans (no (.conjRight (.conjRight e)) _ _)))
    (no (.conjLeft e) _ _)
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
