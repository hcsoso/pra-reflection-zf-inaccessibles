import TimeTravelZF.CheckerStacks

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script.Scan

/-- One new row is checked under the scope assumption for its frame.
The input includes the children in the order in which the rule put them
on the stack. No assumption about the scope of the tail is available. -/
structure RowRule (j : Nat) (g w : Program 2) (test : Program 3) where
  derive : ∀ {m : Nat} {Γ : List (Formula m)} (p d l t a b : Term m),
    let x := atFrame (.numeral j) p d l
    let s := Term.binary (checkerBranches j) x t
    Proof Γ (inScope d l) → Proof Γ (nonzeroTerm s) → Proof Γ (inputOK test s a b) →
    Proof Γ (.eq (.ternary test x (outputs g x a) (outputs w x b)) .one)

variable {g w : Program 2} {test : Program 3} {j : Nat}

def branchFromRow (lt : j < 11) (hg : Pops g (premiseCount j)) (hw : Pops w (premiseCount j))
    (r : RowRule j g w test) : BranchRule j g w test where
  apply := by
    intro m Γ p d l t a b x _ live ok
    have tail := checkerPops j lt test x t a b live ok
    have row : Proof Γ (.eq (.ternary (guarded test) x (outputs g x a) (outputs w x b)) .one) := by
      refine guardIntro test ?_
      have h : Proof (nonzeroTerm (.unary frameScope x) :: Γ) (nonzeroTerm (.unary frameScope x)) :=
        .logical (.premise .zero)
      have scope := liveEq (frameEq (.binary .nodeCode (.numeral j) p) d l) h
      exact r.derive p d l t a b scope (PRA.under _ live) (PRA.under _ ok)
    exact outputTransport (.refl x) (hg x a) (hw x b) (push (guarded test) row tail)

structure Translation (witness : Branches) (test : Program 3) where
  arity : ∀ j, j < 11 → Pops (witness j) (premiseCount j)
  rule : ∀ j, j < 11 → RowRule j (executableBranches j) (witness j) test

variable {witness : Branches}

def translationLocal (r : Translation witness test) :
    Local Source.sourceBuilder (dispatch witness 11 tagProgram) test :=
  sourceLocal fun i lt => branchFromRow lt (executablePops i lt) (r.arity i lt) (r.rule i lt)

def compiledRow (r : Translation witness test) (p : Term n)
    (ok : Proof Δ (.eq (.unary refuteZF p) .one)) :
    Proof Δ (.eq (.ternary test (frame p .zero .zero)
      (.unary (ZF.ScriptStack.compiler Source.sourceBuilder) p)
      (.unary (ZF.ScriptStack.compiler (dispatch witness 11 tagProgram)) p)) .one) :=
  rootRow (translationLocal r) p ok

def conclusionRow (r : Translation witness test) (p a : Term n)
    (ok : Proof Δ (.eq (.binary checkZF p a) .one)) :
    let s := firstState p (denied a)
    Proof Δ (.eq (.ternary test (frame p .zero (denied a))
      (hd (Certification.assembled Source.sourceBuilder rules p s))
      (hd (Certification.assembled (dispatch witness 11 tagProgram) rules p s))) .one) :=
  checkedFormulaRow (translationLocal r) p a ok

end Script.Scan

end TimeTravelZF.Aux.Replay.Numeric.Internal
