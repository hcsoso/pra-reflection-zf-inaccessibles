import TimeTravelZF.CertificateVaryingAtoms

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform
open Program Stopping PRLogic
open Inaccessible.Induction.Transfer
open Pattern (eval)

/-- Both directions of the atomic comparisons feed the same descent
through negation, conjunction and existential quantification. -/
theorem readProgram : ∃ u : Term 2, ∀ (m : Nat) (A : Signed.Formula) (ok : A.arity ≤ m),
    OpenCode.Reads A ok u := by
  obtain ⟨atom,h⟩ := Varying.TermCode.Atomic.atoms
  obtain ⟨binder,w⟩ := Varying.wrappers
  exact ⟨Descend.transfer atom binder,fun _ _ ok => Descend.transferEq h w ok⟩

def RootSymbol (k : Nat) (s : Term 2) :=
  ∀ (m : Nat) (A : Signed.Formula) (ok : A.arity ≤ m),
    eval (two m A.code) s = program (Specialize.rootProgram k A ok)

/-- The formula code and the parameter bound are the only inputs of the
program that produces the specialized root symbol for each fixed k. -/
theorem rootSymbols : ∃ s : Nat → Term 2, ∀ k, RootSymbol k (s k) := by
  obtain ⟨u,h⟩ := readProgram
  exact ⟨fun k => OpenCode.root k u,fun k m A ok => OpenCode.rootEq k ok (h m A ok)⟩

theorem RootSymbol.input {k : Nat} {s : Term 2} (h : RootSymbol k s)
    (m : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) (d : Nat) :
    eval (two m A.code) (RootCode.root width s d) =
      term (Pattern.up (Funded.term k A ok) d) :=
  RootCode.rootEval _ (Specialize.rootProgram k A ok) d rfl (h m A ok)

end TimeTravelZF.Arithmetic.Certificate.Uniform