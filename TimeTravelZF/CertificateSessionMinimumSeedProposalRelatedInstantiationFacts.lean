import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationAction

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
namespace ProofTree.Path.Retain.Related.Instantiation
open Inputs Inputs.Archive Inputs.Archive.Links ObjectWalk
open Arithmetic.Certificate
open Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Assembly
open Cert (header pointer)
open Cert.Vault.Correspondence (agreement)
set_option maxRecDepth 6500
set_option maxHeartbeats 650000


open Inaccessible.Induction Aux Aux.Replay
open Indexed (W fetch)
open Substitution (lift)
open Target (raw l r)
open RenameCode (branch wrap)
variable {P : Program 3}

open NumberFormula (unpack pairEq)
variable (P : Program 3) (t : Term n)
def move (d : Term n) (e : Proof Δ (.eq g x)) : Proof Δ (.eq (D P t g d) (D P t x d)) :=
  mapThree (Ternary.scan (step P)) e (.refl _) (.refl _)
def unchanged (d : Term n) (h : ∀ i : Nat, 5 ≤ i → i ≤ 11 → Proof Δ (Formula.eq (hd g) (.numeral i)).neg) :
    Proof Δ (.eq (D P t g d) g) := by
  refine (Ternary.expose (step P) _ _ _).eqTrans ?_
  refine Ternary.skip 5 (h 5 (by decide) (by decide)) _ ?_
  refine Ternary.skip 6 (h 6 (by decide) (by decide)) _ ?_
  refine Ternary.skip 7 (h 7 (by decide) (by decide)) _ ?_
  refine Ternary.skip 8 (h 8 (by decide) (by decide)) _ ?_
  refine Ternary.skip 9 (h 9 (by decide) (by decide)) _ ?_
  refine Ternary.skip 10 (h 10 (by decide) (by decide)) _ ?_
  refine Ternary.skip 11 (h 11 (by decide) (by decide)) _ ?_
  exact Ternary.liftEq (Ternary.src _ _ _ _)
def low (d : Term n) (j : Nat) (lt : j < 5) (h : Proof Δ (.eq (hd g) (.numeral j))) :
    Proof Δ (.eq (D P t g d) g) := by
  apply unchanged P t
  intro i hi _
  exact .impIntro (.impElim (Anchor.distinct j i (by omega)) ((PRA.under _ h.symmEq).eqTrans assumeEq))
def row (d : Term n) (h : Proof Δ (.eq (hd g) (.numeral 5))) :
    Proof Δ (.eq (rhs (D P t g d)) (rhs g)) := by
  have e := (move P t d (pairEq (j := 4) h)).eqTrans (lift5 P t _ _ _)
  exact (mapOne .rightCode ((mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _))).eqTrans
    (pairFields.right _ _)
def both (d : Term n) (h : Proof Δ (.eq (hd g) (.numeral 9))) :
    Proof Δ (.conj (.eq (lhs (D P t g d)) (D P t (lhs g) d)) (.eq (rhs (D P t g d)) (D P t (rhs g) d))) := by
  have e := (move P t d (pairEq (j := 8) h)).eqTrans (lift9 P t _ _ _)
  have t := (mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _)
  exact .conjIntro ((mapOne .leftCode t).eqTrans (pairFields.left _ _))
    ((mapOne .rightCode t).eqTrans (pairFields.right _ _))
def neg (d : Term n) (h : Proof Δ (.eq (hd g) (.numeral 8))) :
    Proof Δ (.eq (tl (D P t g d)) (D P t (tl g) d)) := by
  have e := (move P t d (NumberFormula.unpack (j := 7) h)).eqTrans (lift8 P t _ _)
  exact (mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _)
def object (d : Term n) (h : Proof Δ (.eq (hd g) (.numeral 10))) :
    Proof Δ (.eq (tl (D P t g d)) (D P t (tl g) d)) := by
  have e := (move P t d (NumberFormula.unpack (j := 9) h)).eqTrans (lift10 P t _ _)
  exact (mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _)
def number (d : Term n) (h : Proof Δ (.eq (hd g) (.numeral 11))) :
    Proof Δ (.eq (tl (D P t g d)) (D P t (tl g) (.unary .succ d))) := by
  have e := (move P t d (NumberFormula.unpack (j := 10) h)).eqTrans (lift11 P t _ _)
  exact (mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _)


end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
