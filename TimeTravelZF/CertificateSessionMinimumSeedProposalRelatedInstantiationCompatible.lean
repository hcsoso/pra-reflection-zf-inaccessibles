import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationFacts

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

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Step.Total (Spec)
open NumberFormula (ident change atom)
variable (P : Program 3)
def spec : Spec := ⟨Test.code (compatible (.var (n := 3) 2) (D P (.var 0) (.var 2) (.var 1)))⟩
theorem plain : QuantifierFree (compatible (.var (n := 3) 2) (D P (.var 0) (.var 2) (.var 1))) :=
  .conj (.eq _ _) (.eq _ _)
theorem lawSub (m d x : Term n) :
    (compatible (.var 2) (D P (.var 0) (.var 2) (.var 1))).subst (Scan.inputs m d x) = compatible x (D P m x d) := by
  simp only [compatible,D,Ternary.run,Links.shape,Denials.rank,Formula.subst,
    Term.subst_ternary,Term.subst_unary,Term.subst]
  rfl
def write (h : Proof Δ (compatible x (D P m x d))) : Proof Δ ((spec P).claim m d x) := by
  rw [← lawSub P m] at h
  exact (Test.correct _ (plain P)).give h
def read (h : Proof Δ ((spec P).claim m d x)) : Proof Δ (compatible x (D P m x d)) := by
  rw [← lawSub P m]
  exact (Test.correct _ (plain P)).take h
def known (m d x y : Term n) (j : Nat) (lt : j < 12) :
    (spec P).Case m d (joinCode j x y) := by
  intro Γ h
  apply write P
  by_cases small : j < 5
  · exact ident (low P m d j small (headEq _ _))
  match j with
  | 0 => exact False.elim (by omega)
  | 1 => exact False.elim (by omega)
  | 2 => exact False.elim (by omega)
  | 3 => exact False.elim (by omega)
  | 4 => exact False.elim (by omega)
  | 5 => exact change (lift5 P m _ _ d) (atom (fitOfGap (numeralSum 5 2)) _ _)
  | 6 => exact change (lift6 P m _ _ d) (atom (fitOfGap (numeralSum 6 1)) _ _)
  | 7 => exact change (lift7 P m _ _ d) (atom (fitOfGap (numeralSum 7 0)) _ _)
  | 8 => exact change (lift8 P m _ d) (Signature.negate (read P
      ((spec P).usePrior h (WidthScan.less d (rightBound (.numeral 8) (pair x y))))))
  | 9 =>
    exact change (lift9 P m _ _ d) (Signature.both
      (read P ((spec P).usePrior h (WidthScan.less d (Translation.lhsLt (.numeral 9) x y))))
      (read P ((spec P).usePrior h (WidthScan.less d (Translation.rhsLt (.numeral 9) x y)))))
  | 10 => exact change (lift10 P m _ d) (Signature.bind (withinSelf _) (read P
      ((spec P).usePrior h (WidthScan.less d (rightBound (.numeral 10) (pair x y))))))
  | 11 => exact change (lift11 P m _ d) (Signature.bind (fitOfGap (numeralSum 10 1)) (read P
      ((spec P).usePrior h (WidthScan.deeper d (rightBound (.numeral 11) (pair x y))))))
  | j+12 => exact False.elim (by omega)
def search (m d j x y : Term n) (k : Nat) (bound : k ≤ 12) :
    ∀ (Γ : List (Formula n)), Elevate.Miss Γ j k →
      Proof Γ ((spec P).prior (WidthScan.key (Translation.split j x y) d) m) →
      Proof Γ ((spec P).claim m d (Translation.split j x y)) := by
  by_cases lt : k < 12
  · have ih := @search m d j x y (k+1) lt
    intro Γ no h
    let E := Formula.eq j (.numeral k)
    refine casesOf (P := E) (Q := E.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
    · exact (spec P).changeCase (mapTwo .nodeCode (assumeEq : Proof (E :: Γ) E) (.refl _))
        (PRA.under _ h) (known P m d x y k lt)
    · refine ih _ ?_ (PRA.under _ h)
      intro i hi
      by_cases e : i = k
      · subst i
        exact .logical (.premise .zero)
      exact PRA.under _ (no i (by omega))

  · have e : k = 12 := by omega
    subst k
    intro Γ no _
    apply write P
    apply ident
    apply unchanged P m
    intro i _ hi
    exact .impIntro (.impElim (PRA.under _ (no i (by omega)))
      ((headEq _ _).symmEq.eqTrans assumeEq))
termination_by 12 - k

def localRule : (spec P).Local :=
  (spec P).assemble (fun m d _ _ => write P (ident (low P m d 0 (by decide) ((mapOne .leftCode predZero).eqTrans leftZero))))
    (fun m d j x y Γ => search P m d j x y 0 (by decide) Γ (fun _ lt => False.elim (by omega)))


def compatibleAt (t g d : Term n) : Proof Δ (compatible g (D P t g d)) :=
  read P ((spec P).prove (localRule P) t d g)


end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
