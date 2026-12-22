import TimeTravelZF.CertificateSessionMinimumSeedProposalBookResult

/-! Numerical acceptance of the closed PRA deductions for a uniform generator. -/
set_option autoImplicit false
set_option maxRecDepth 9000
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup.PRAEvidence
open Program Stopping PRLogic Coding
open Inaccessible.Induction
open Uniform (law unaryLaw atArity)

/-- Check an arithmetic proof code against its width and conclusion in the empty context. -/
def checkWith (step : Program 2) : Program 3 :=
  equalP ((course step).apply₁ (.proj 2)) Scan.target

theorem exactWith {step : Program 2} (sound : Base.sound step)
    (complete : Base.complete step) {n : Nat} (A : Formula n) (q : Nat) :
    (checkWith step).eval (three n (formula A) q) = 1 ↔
      ∃ h : PRA.Proof [] A, q = arithmetic h := by
  rw [checkWith,eval_equalP]
  have e : Scan.target.eval (three n (formula A) q) = sequent [] A := by
    rw [Scan.target,app₂,eval_nodeCode,app₂,eval_nodeCode]
    rfl
  rw [e]
  change (course step).eval (Fin.cases q Fin.elim0) = sequent [] A ↔ _
  constructor
  · intro eq
    have ok := sound q
    rw [eq] at ok
    exact Base.recover (ok.resolve_left (node_ne_nil _ _))
  · rintro ⟨h,rfl⟩
    exact complete h

def checker := checkWith Base.proofStep

theorem checkerIff {n : Nat} (A : Formula n) (q : Nat) :
    checker.eval (three n (formula A) q) = 1 ↔
      ∃ h : PRA.Proof [] A, q = arithmetic h :=
  exactWith Base.proofSound Base.proofComplete A q

theorem accepts {n : Nat} {A : Formula n} (h : PRA.Proof [] A) :
    checker.eval (three n (formula A) (arithmetic h)) = 1 :=
  (checkerIff A _).mpr ⟨h,rfl⟩

/-- The same binary program supplies both parameter conventions. -/
theorem certificates {k : Nat} (h : Results k) :
    ∃ (F : Program 2) (p q : Nat),
      checker.eval (three 0 (formula (law (Checked.checker k) (Target.statement k) F)) p) = 1 ∧
      checker.eval (three 0 (formula (unaryLaw (Checked.checker k)
        (atArity (Target.statement k)) (atArity F))) q) = 1 := by
  obtain ⟨F,⟨u⟩,⟨v⟩⟩ := h
  exact ⟨F,arithmetic u,arithmetic v,accepts u,accepts v⟩

/-- A numerical PRA certificate for the one-input generator at the formula's least arity. -/
theorem unary {k : Nat} (h : Results k) :
    ∃ (F : Program 1) (q : Nat),
      checker.eval (three 0 (formula (unaryLaw (Checked.checker k)
        (atArity (Target.statement k)) F)) q) = 1 := by
  obtain ⟨F,_,q,_,ok⟩ := certificates h
  exact ⟨atArity F,q,ok⟩

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup.PRAEvidence