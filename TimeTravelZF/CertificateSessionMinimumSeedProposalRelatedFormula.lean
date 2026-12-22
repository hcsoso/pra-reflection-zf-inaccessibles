import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenNumber
import TimeTravelZF.CertificateSessionMinimumSeedProposalMainBatch
import TimeTravelZF.CertificateSessionMinimumSeedProposalStockAccess
import TimeTravelZF.CertificateSessionMinimumSeedScannerEither
import TimeTravelZF.CertificateSessionMinimumSeedSwitchLoop
import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.NumberFormula
open Script.Scan Inputs Inputs.Archive Inputs.Archive.Links
open Arithmetic.Certificate
open Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Step.Total (Spec)
open Assembly
variable {g x y t a b d i j m : Term n}
set_option maxRecDepth 6500
set_option maxHeartbeats 230000


def D (g d : Term n) := NumberLift.lifted g d
def move (d : Term n) (e : Proof Δ (.eq g x)) : Proof Δ (.eq (D g d) (D x d)) :=
  mapTwo (Indexed.scan NumberLift.action) e (.refl _)
def skip (i : Nat) (e : Proof Δ (Formula.eq (hd g) (.numeral i)).neg)
    {p : Program 2} (q : Program 2) (h : Proof Δ (gets NumberLift.action p g d x)) :
    Proof Δ (gets NumberLift.action (Symbol.branch i q p) g d x) := by
  let σ := Assembly.env NumberLift.action g d
  have k := unaryComp tailP Indexed.X σ (sourceAt (Δ := Δ) NumberLift.action g d)
  have t : Proof Δ (.eq (.app (Scan.MP.lhs Indexed.X) σ) (hd g)) :=
    k.eqTrans (unaryComp .leftCode .pred (Fin.cases g Fin.elim0) (.refl _))
  exact takeZero _ _ _ σ (Elevate.miss t (constantAt i σ) e) h
def unchanged (d : Term n) (h : ∀ i : Nat, 5 ≤ i → i ≤ 11 → Proof Δ (Formula.eq (hd g) (.numeral i)).neg) :
    Proof Δ (.eq (D g d) g) := by
  refine (unfoldAt NumberLift.action _ _).eqTrans ?_
  refine skip 5 (h 5 (by decide) (by decide)) _ ?_
  refine skip 6 (h 6 (by decide) (by decide)) _ ?_
  refine skip 7 (h 7 (by decide) (by decide)) _ ?_
  refine skip 8 (h 8 (by decide) (by decide)) _ ?_
  refine skip 9 (h 9 (by decide) (by decide)) _ ?_
  refine skip 10 (h 10 (by decide) (by decide)) _ ?_
  refine skip 11 (h 11 (by decide) (by decide)) _ ?_
  exact sourceAt _ _ _
def low (d : Term n) (j : Nat) (lt : j < 5) (h : Proof Δ (.eq (hd g) (.numeral j))) :
    Proof Δ (.eq (D g d) g) := by
  apply unchanged
  intro i hi _
  exact .impIntro (.impElim (Anchor.distinct j i (by omega)) ((PRA.under _ h.symmEq).eqTrans assumeEq))
def unpack {j : Nat} (h : Proof Δ (.eq (hd g) (.numeral (j+1)))) :
    Proof Δ (.eq g (tagTerm (j+1) (tl g))) := by
  have live : Proof Δ (nonzeroTerm g) := by
    refine .impIntro (.impElim (.succNotZero (.numeral j)) ?_)
    exact (PRA.under _ h.symmEq).eqTrans ((mapOne .leftCode
      ((mapOne .pred assumeEq).eqTrans predZero)).eqTrans leftZero)
  exact (PairRange.nonempty live).symmEq.eqTrans (mapTwo .nodeCode h (.refl _))
def pairEq {j : Nat} (h : Proof Δ (.eq (hd g) (.numeral (j+1)))) :
    Proof Δ (.eq g (joinCode (j+1) (lhs g) (rhs g))) :=
  (unpack h).eqTrans (mapTwo .nodeCode (.refl _) (PairRange.allPairs _).symmEq)
def row (d : Term n) (h : Proof Δ (.eq (hd g) (.numeral 5))) :
    Proof Δ (.eq (rhs (D g d)) (rhs g)) := by
  have e := (move d (pairEq (j := 4) h)).eqTrans (NumberLift.lift5 _ _ _)
  exact (mapOne .rightCode ((mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _))).eqTrans
    (pairFields.right _ _)
def both (d : Term n) (h : Proof Δ (.eq (hd g) (.numeral 9))) :
    Proof Δ (.conj (.eq (lhs (D g d)) (D (lhs g) d)) (.eq (rhs (D g d)) (D (rhs g) d))) := by
  have e := (move d (pairEq (j := 8) h)).eqTrans (NumberLift.lift9 _ _ _)
  have t := (mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _)
  exact .conjIntro ((mapOne .leftCode t).eqTrans (pairFields.left _ _))
    ((mapOne .rightCode t).eqTrans (pairFields.right _ _))
def neg (d : Term n) (h : Proof Δ (.eq (hd g) (.numeral 8))) :
    Proof Δ (.eq (tl (D g d)) (D (tl g) d)) := by
  have e := (move d (unpack (j := 7) h)).eqTrans (NumberLift.lift8 _ _)
  exact (mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _)
def object (d : Term n) (h : Proof Δ (.eq (hd g) (.numeral 10))) :
    Proof Δ (.eq (tl (D g d)) (D (tl g) d)) := by
  have e := (move d (unpack (j := 9) h)).eqTrans (NumberLift.lift10 _ _)
  exact (mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _)
def number (d : Term n) (h : Proof Δ (.eq (hd g) (.numeral 11))) :
    Proof Δ (.eq (tl (D g d)) (D (tl g) (.unary .succ d))) := by
  have e := (move d (unpack (j := 10) h)).eqTrans (NumberLift.lift11 _ _)
  exact (mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _)
end TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.NumberFormula
end TimeTravelZF.Aux.Replay.Numeric.Internal