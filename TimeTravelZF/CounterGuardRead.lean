import TimeTravelZF.CounterGuardSyntax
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

open Binary.Composite (raised atRaised)

def comparison (A : Pattern) :=
  ((Pattern.eq 1 2).conj ((atSlot (raised A) 2 0).conj (.mem 1 0))).ex.ex

theorem rendered (u : Signed.Term) (k : Nat) :
    Pattern.ofZF (ZF.Omega.translate k (guard u)) = comparison (value u) := by
  unfold guard comparison
  rw [atRaised,shiftedValue,ZF.Omega.translate,ZF.Omega.atom,shiftValue]
  rfl

def moveMember : Derives (m+3) [.eq 1 2,.mem 1 0,(Pattern.mem 2 0).neg] :=
  .replace 1 2 (.mem 0 1) (by simp only [Pattern.width]; omega)
    (.head _) (.tail _ (.head _)) (.tail _ (.tail _ (.head _)))

/-- The comparison's left witness equals the candidate. Its right
witness represents the value of the bound at the original parameters. -/
def readAt (A : Pattern) :
    Derives (m+3) [.eq 1 2,atSlot (raised A) 2 0,.mem 1 0,
      (Atom.twice (failure (raised A) output)).neg,(belowAt 2).neg] := by
  refine .instanceAt ((Pattern.value 0 0).conj (.mem 3 0)) 0 (by omega) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) ?_
  refine .split (.value 0 0) (.mem 2 0) (.head _) ?_ ?_
  · exact Atom.applyFailure (raised A) output 0 (by omega) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
  · exact weaken moveMember (by simp [List.cons_subset])

def readGuard (A : Pattern) :
    Derives (m+1) [(belowAt 0).neg,comparison A,(failure A output).neg.lift] := by
  refine .witness _ (.tail _ (.head _)) (.witness _ (.head _) ?_)
  refine .unpack (.eq 1 2) ((atSlot (raised A) 2 0).conj (.mem 1 0)) (.head _) ?_
  refine .unpack (atSlot (raised A) 2 0) (.mem 1 0) (.tail _ (.head _)) ?_
  apply weaken (readAt A)
  simp only [List.cons_subset,List.nil_subset,and_true]
  exact ⟨(.tail _ (.tail _ (.head _))),(.head _),(.tail _ (.head _)),(.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))),(.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))⟩

def syntaxAt (k : Nat) (δ : Signed.Formula) := Pattern.ofZF (ZF.Omega.translate k δ)

theorem codeAt (ρ : Rename.Slots n) (k : Nat) (δ : Signed.Formula) :
    Pattern.code ρ Term.numeral (syntaxAt k δ) = matrixCode k δ :=
  Pattern.quoted _

theorem widthAt (ok : δ.arity ≤ k) : (syntaxAt k δ).width ≤ k+1 := by
  rw [syntaxAt,Pattern.ofZF_width]
  exact ZF.Omega.scoped_translate _ ok

theorem guardCode (p : Term n) (k : Nat) (u : Signed.Term) :
    Pattern.code (resultAt p) Term.numeral (comparison (value u)) = matrixCode k (guard u) := by
  rw [← rendered u k,Pattern.quoted]
  rfl

end Bounded
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
