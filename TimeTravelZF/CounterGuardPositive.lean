import TimeTravelZF.CounterGuardRead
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

variable {u : Signed.Term} {δ : Signed.Formula} {k : Nat}

/-- A chosen numeral comes with membership in the least inductive set.
Plugging it into the denied existential leaves the body unchanged. -/
def presentBody (k : Nat) (A : Pattern) :
    Derives (k+2) [A,.mem 0 (k+1),((Pattern.mem 0 (k+1)).conj A).ex.neg.lift] := by
  let B := (Pattern.mem 0 (k+1)).conj A
  refine .instanceAt (B.rename (ZF.up Nat.succ)) 0 (by omega) (.tail _ (.tail _ (.head _))) ?_
  have e : (B.rename (ZF.up Nat.succ)).plug 0 = B := by
    unfold Pattern.plug
    rw [renameTwice]
    have iden : ZF.push 0 id ∘ ZF.up Nat.succ = id := by
      funext i; cases i <;> rfl
    rw [iden,renameSelf]
  rw [e]
  refine .split (.mem 0 (k+1)) A (.head _) ?_ ?_
  · exact .clash _ (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
  · exact .clash _ (.tail _ (.tail _ (.head _))) (.head _)

def supplyBody (i : Term n) (ok : δ.arity ≤ xs.length+1) (c : MatrixCheck (i :: xs) δ) :
    Given (i :: xs) Term.numeral
      [.mem 0 (xs.length+1),(syntaxAt xs.length δ.ex).neg.lift]
      (NumberTerms.formula (i :: xs) δ) := by
  refine Given.cutAt (A := syntaxAt (xs.length+1) δ) (widthAt ok)
    (Given.pureTask (Task.fixed (presentBody xs.length (syntaxAt (xs.length+1) δ)))) ?_
  refine ⟨c.yesCode,c.yesCost,?_⟩
  intro Δ d g b env s h
  have no := s.get (.head _)
  rw [Pattern.code,codeAt] at no
  exact c.positive b env.checking h no

def choose (i : Term n) (ok : δ.arity ≤ xs.length+1) (c : MatrixCheck (i :: xs) δ) :
    Given xs Term.numeral [(syntaxAt xs.length δ.ex).neg] (NumberTerms.formula (i :: xs) δ) :=
  let r := supplyBody i ok c
  ⟨Task.chooseCode xs.length i r.program,Task.chooseCost i r.cost,
    fun b env s h => Task.chooseRun i b env s (fun fresh supply => r.run _ fresh supply h)⟩

def selected (u : Signed.Term) (c : MatrixCheck (NumberTerms.under xs) δ) :=
  Search.answer c.decision.test Term.var (NumberTerms.expr xs u)

def chosenTrue (c : MatrixCheck (NumberTerms.under xs) δ)
    (h : Proof Δ (NumberTerms.formula xs (bounded u δ))) :
    Proof Δ (NumberTerms.formula (selected u c :: xs) (body u δ)) := by
  rw [bounded,NumberTerms.formula,asGuard] at h
  rw [← instanceEq,asGuard]
  exact Search.witness c.decision (Search.ofExistence c.decision h)

def positive (ok : (body u δ).arity ≤ xs.length+1) (c : MatrixCheck (NumberTerms.under xs) δ)
    (yes : MatrixCheck (selected u c :: xs) (body u δ)) :
    Given xs Term.numeral [(syntaxAt xs.length (bounded u δ)).neg]
      (NumberTerms.formula xs (bounded u δ)) :=
  let r := choose _ ok yes
  ⟨r.program,r.cost,fun b env s h => r.run b env s (chosenTrue c h)⟩

end Bounded
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
