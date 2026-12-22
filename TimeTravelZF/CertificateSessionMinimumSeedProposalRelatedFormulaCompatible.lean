import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenIndex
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


def spec : Spec := ⟨Test.code (compatible (.var (n := 3) 2) (D (.var 2) (.var 1)))⟩
theorem plain : QuantifierFree (compatible (.var (n := 3) 2) (D (.var 2) (.var 1))) :=
  .conj (.eq _ _) (.eq _ _)
theorem lawSub (m d x : Term n) :
    (compatible (.var 2) (D (.var 2) (.var 1))).subst (Scan.inputs m d x) = compatible x (D x d) := by
  simp only [compatible,D,NumberLift.lifted,Links.shape,Denials.rank,Formula.subst,
    Term.subst_unary,Term.subst_binary,Term.subst]
  rfl
def write (h : Proof Δ (compatible x (D x d))) : Proof Δ (spec.claim m d x) := by
  rw [← lawSub m] at h
  exact (Test.correct _ plain).give h
def read (h : Proof Δ (spec.claim m d x)) : Proof Δ (compatible x (D x d)) := by
  rw [← lawSub m]
  exact (Test.correct _ plain).take h
def change (e : Proof Δ (.eq x y)) (h : Proof Δ (compatible g y)) :
    Proof Δ (compatible g x) :=
  .conjIntro (h.conjLeft.eqTrans (mapOne (course shapeStep) e.symmEq))
    (h.conjRight.eqTrans (mapOne gradeCode e.symmEq))
def ident (e : Proof Δ (.eq x g)) : Proof Δ (compatible g x) :=
  change e (.conjIntro (.refl _) (.refl _))

def atom {j : Nat} (h : Proof Δ (Internal.lower (.numeral 7) (.numeral j))) (a b : Term n) :
    Proof Δ (compatible (tagTerm j a) (tagTerm j b)) := by
  have l := Signature.atom (f := tagTerm j a) (replaceBound (.refl _) (headEq _ _).symmEq h)
  have r := Signature.atom (f := tagTerm j b) (replaceBound (.refl _) (headEq _ _).symmEq h)
  exact .conjIntro (l.conjLeft.eqTrans ((mapTwo .nodeCode
    ((headEq _ _).eqTrans (headEq _ _).symmEq) (.refl _)).eqTrans r.conjLeft.symmEq))
    (l.conjRight.eqTrans r.conjRight.symmEq)
def known (m d x y : Term n) (j : Nat) (lt : j < 12) :
    spec.Case m d (joinCode j x y) := by
  intro Γ h
  apply write
  by_cases small : j < 5
  · exact ident (NumberLift.low j small _ d)
  match j with
  | 0 => exact False.elim (by omega)
  | 1 => exact False.elim (by omega)
  | 2 => exact False.elim (by omega)
  | 3 => exact False.elim (by omega)
  | 4 => exact False.elim (by omega)
  | 5 => exact change (NumberLift.lift5 _ _ d) (atom (fitOfGap (numeralSum 5 2)) _ _)
  | 6 => exact change (NumberLift.lift6 _ _ d) (atom (fitOfGap (numeralSum 6 1)) _ _)
  | 7 => exact change (NumberLift.lift7 _ _ d) (atom (fitOfGap (numeralSum 7 0)) _ _)
  | 8 => exact change (NumberLift.lift8 _ d) (Signature.negate (read
      (spec.usePrior h (WidthScan.less d (rightBound (.numeral 8) (pair x y))))))
  | 9 =>
    exact change (NumberLift.lift9 _ _ d) (Signature.both
      (read (spec.usePrior h (WidthScan.less d (Translation.lhsLt (.numeral 9) x y))))
      (read (spec.usePrior h (WidthScan.less d (Translation.rhsLt (.numeral 9) x y)))))
  | 10 => exact change (NumberLift.lift10 _ d) (Signature.bind (withinSelf _) (read
      (spec.usePrior h (WidthScan.less d (rightBound (.numeral 10) (pair x y))))))
  | 11 => exact change (NumberLift.lift11 _ d) (Signature.bind (fitOfGap (numeralSum 10 1)) (read
      (spec.usePrior h (WidthScan.deeper d (rightBound (.numeral 11) (pair x y))))))
  | j+12 => exact False.elim (by omega)
def search (m d j x y : Term n) (k : Nat) (bound : k ≤ 12) :
    ∀ (Γ : List (Formula n)), Elevate.Miss Γ j k →
      Proof Γ (spec.prior (WidthScan.key (Translation.split j x y) d) m) →
      Proof Γ (spec.claim m d (Translation.split j x y)) := by
  by_cases lt : k < 12
  · have ih := @search m d j x y (k+1) lt
    intro Γ no h
    let E := Formula.eq j (.numeral k)
    refine casesOf (P := E) (Q := E.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
    · exact spec.changeCase (mapTwo .nodeCode (assumeEq : Proof (E :: Γ) E) (.refl _))
        (PRA.under _ h) (known m d x y k lt)
    · refine ih _ ?_ (PRA.under _ h)
      intro i hi
      by_cases e : i = k
      · subst i
        exact .logical (.premise .zero)
      exact PRA.under _ (no i (by omega))

  · have e : k = 12 := by omega
    subst k
    intro Γ no _
    apply write
    apply ident
    apply unchanged
    intro i _ hi
    exact .impIntro (.impElim (PRA.under _ (no i (by omega)))
      ((headEq _ _).symmEq.eqTrans assumeEq))
termination_by 12 - k

def localRule : spec.Local :=
  spec.assemble (fun m d _ _ => write (ident (low d 0 (by decide) ((mapOne .leftCode predZero).eqTrans leftZero))))
    (fun m d j x y Γ => search m d j x y 0 (by decide) Γ (fun _ lt => False.elim (by omega)))


def compatibleAt (g d : Term n) : Proof Δ (compatible g (D g d)) :=
  read (spec.prove localRule .zero d g)
end TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.NumberFormula
end TimeTravelZF.Aux.Replay.Numeric.Internal