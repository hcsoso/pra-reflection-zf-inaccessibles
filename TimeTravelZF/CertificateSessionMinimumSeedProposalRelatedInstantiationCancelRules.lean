import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationComplete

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

namespace Cancel


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Step.Total (Spec)

open Elevate (num Miss)
open LiftNumber (numP)
open Translation (split lhsLt rhsLt)
open NumberLift (term fixed parts body)

def zeroVar : Term n := tagTerm 0 .zero
def restore (x d : Term n) := substNum Numerals.op zeroVar (.binary numP x (.unary .succ d)) d
def reset (x d : Term n) := D Numerals.op zeroVar (NumberFormula.D x (.unary .succ d)) d
def law (b : Bool) (d x : Term n) := if b then Formula.imp (term x) (.eq (restore x d) x)
  else Formula.imp (fixed x) (.eq (reset x d) x)
def spec (b : Bool) : Spec := ⟨Test.code (law b (.var 1) (.var 2) (n := 3))⟩
theorem plain (b : Bool) : QuantifierFree (law b (.var (n := 3) 1) (.var 2)) := by
  cases b <;> exact .imp (.eq _ _) (.eq _ _)
theorem lawSub (b : Bool) (m d x : Term n) :
    (law b (.var 1) (.var 2)).subst (Scan.inputs m d x) = law b d x := by
  cases b <;> simp only [law,NumberLift.term,NumberLift.fixed,Elevate.num,Consistency.num,Opening.R,Evaluation.raw,AddressCode.quoted,
    restore,reset,substNum,D,Ternary.run,NumberFormula.D,NumberLift.lifted,zeroVar,tagTerm,Term.numeral,
    Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst,↓reduceIte,Bool.false_eq_true]
  all_goals rfl
variable {mode : Bool}
def write (h : Proof Δ (law mode d x)) : Proof Δ ((spec mode).claim m d x) := by
  rw [← lawSub mode m] at h
  exact (Test.correct (Scan.inputs m d x) (plain mode)).give h
def read (h : Proof Δ ((spec mode).claim m d x)) : Proof Δ (law mode d x) := by
  rw [← lawSub mode m]
  exact (Test.correct (Scan.inputs m d x) (plain mode)).take h

structure Rules (mode : Bool) (count : Nat) where
  empty : ∀ {n : Nat} (m d : Term n), (spec mode).Case m d .zero
  known : ∀ {n : Nat} (m d x y : Term n) (j : Nat), j < count →
    (spec mode).Case m d (joinCode j x y)
  other : ∀ {n : Nat} {Δ : List (Formula n)} {j : Term n} (d x y : Term n),
    Miss Δ j count → Proof Δ (law mode d (Translation.split j x y))
variable {count : Nat}
def search (c : Rules mode count) (m d j x y : Term n) (k : Nat) (bound : k ≤ count) :
    ∀ (Γ : List (Formula n)), Miss Γ j k →
      Proof Γ ((spec mode).prior (WidthScan.key (Translation.split j x y) d) m) →
      Proof Γ ((spec mode).claim m d (Translation.split j x y)) := by
  by_cases lt : k < count
  · have ih := @search c m d j x y (k+1) lt
    intro Γ no h
    let E := Formula.eq j (.numeral k)
    refine casesOf (P := E) (Q := E.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
    · exact (spec mode).changeCase (mapTwo .nodeCode (assumeEq : Proof (E :: Γ) E) (.refl _))
        (PRA.under _ h) (c.known m d x y k lt)
    · refine ih _ ?_ (PRA.under _ h)
      intro i hi
      by_cases e : i = k
      · subst i
        exact .logical (.premise .zero)
      exact PRA.under _ (no i (by omega))
  · have e : k = count := by omega
    subst k
    intro Γ no _
    exact write (c.other d x y no)
termination_by count - k

def localRule (c : Rules mode count) : (spec mode).Local :=
  (spec mode).assemble c.empty
    (fun m d j x y Γ => search c m d j x y 0 (by omega) Γ (fun _ lt => False.elim (by omega)))
def global (c : Rules mode count) (d x : Term n) : Proof Δ (law mode d x) :=
  read ((spec mode).prove (localRule c) .zero d x)
end Cancel


end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
