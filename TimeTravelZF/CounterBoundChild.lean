import TimeTravelZF.CounterBoundSide
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Evaluation
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger.Seal.Back.Uniform
variable {g b q w : Term n} {xs : List (Term n)} {P Q : Formula n}

open Template
variable {ρ : Rename.Slots n} {Γ Ω : List Pattern} {A : Pattern}

namespace Graph
open Extension
namespace Bounded
open Graph.Trace
variable {m : Nat} {i j : Term n}

namespace Parameters
variable {k : Nat} {h : Term n} {δ : Signed.Formula}

def input (n : Nat) : Fin n → Term (n+1) := fun j => .var j.succ

theorem restore (n : Nat) :
    (Fin.cases (Term.var 0) (input n) : Fin (n+1) → Term (n+1)) = Term.var := by
  funext j
  cases j using Fin.cases <;> rfl

theorem raised (xs : List (Term n)) :
    xs.map (Term.subst (input n)) = xs.map (Term.rename Fin.succ) := by
  apply List.map_congr_left
  intro x _
  rw [← Term.subst_var (x.rename Fin.succ),Term.subst_rename]
  rfl

def instanceFrame (c : MatrixCheck (NumberTerms.under xs) δ) :=
  frame c.decision.test xs δ c.noCode c.noCost

def child (c : MatrixCheck (NumberTerms.under xs) δ) :
    (instanceFrame c).AtIndex (input n) (.var 0) := by
  intro Δ p d g b u lt sc num
  change Proof Δ (side c.decision.test xs δ (input n) p d g) at u
  have r := Proof.conjRight u
  have sz : Proof Δ (Internal.lower d (.numeral (xs.length+2))) := .conjLeft r
  have w := Proof.conjRight r
  have om : Proof Δ (present g (Numerals.omegaAt (xs.length+1))) := .conjLeft w
  have v := Proof.conjRight w
  have mat : Proof Δ (present g (matrixCode (xs.length+1) δ)) := .conjLeft v
  have recd : Proof Δ (record g 1 (xs.map (Term.subst (input n)))) := .conjRight v
  rw [raised] at recd
  have env : Environment Δ (NumberTerms.under xs) d (TreeScan.push (test (.var 0)) g) true := by
    refine ⟨sc,values (move (fun _ h => presentTail _ h) recd) num,?_,?_⟩
    · simp only [NumberTerms.under,List.length_cons,List.length_map]
      exact cover sz
    · intro _
      simp only [NumberTerms.under,List.length_cons,List.length_map]
      exact presentTail _ om
  have failed : Proof Δ (NumberTerms.formula (NumberTerms.under xs) δ).neg := by
    refine .impIntro (.impElim (PRA.under _ (.conjLeft u))
      (Search.complete (PRA.under _ lt) ?_))
    unfold Search.passes Search.check
    rw [restore]
    exact c.decision.correct.give (.logical (.premise .zero))
  change Proof Δ (segment (call c.noCode (input n) (.var 0)) d (TreeScan.push (test (.var 0)) g) b
    (call c.noCost (input n) (.var 0)))
  unfold call
  rw [restore,Term.subst_var,Term.subst_var]
  apply c.negative b env failed
  simp only [NumberTerms.under,List.length_cons,List.length_map]
  exact presentTail _ mat

def run (c : MatrixCheck (NumberTerms.under xs) δ) (b : Term n)
    (sc : Proof Δ (inScope d g)) (cov : Clauses.Covers Δ d (xs.length+2) Term.numeral)
    (om : Proof Δ (present g (Numerals.omegaAt (xs.length+1))))
    (params : Listed g 1 xs Δ)
    (mat : Proof Δ (present g (matrixCode (xs.length+1) δ)))
    (bound : Proof Δ (present g (below p)))
    (fail : Proof Δ (Search.found c.decision.test Term.var p).neg) :
    Proof Δ (segment (script c.noCode Term.var p) d g b (total c.noCost Term.var p)) := by
  refine (instanceFrame c).refute (σ := Term.var) (child c) b ?_ sc bound
  change Proof Δ (side c.decision.test xs δ Term.var p d g)
  refine .conjIntro fail (.conjIntro (cov (xs.length+1) (by omega))
    (.conjIntro om (.conjIntro mat ?_)))
  have e : xs.map (Term.subst Term.var) = xs := by
    rw [show (Term.subst Term.var : Term n → Term n) = id from funext Term.subst_var,List.map_id]
  rw [e]
  exact pack xs 1 params

end Parameters
end Bounded
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
