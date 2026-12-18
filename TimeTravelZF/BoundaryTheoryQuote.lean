import TimeTravelZF.BoundaryTheoryPrograms
import TimeTravelZF.QuoteDiagonal
import TimeTravelZF.AuxInterpret
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Theory.Compile
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script Script.Scan TreeScan
open TreeScan.Travel.Agreement ZF.ScriptStack
variable {n : Nat} {Δ : List (Formula n)} {p a g t b : Term n}

open Aux Rename ZF.Bisimulation

def interpreted (A : ZF.Formula) := F.embed (templates.translate A)

def quote (xs : Fin 2 → Term n) (A : ZF.Formula) :
    Proof Δ (.eq (.app (Source.Quote.form (interpreted A)) xs)
      (rendered (shapeTerm 0 Term.numeral A))) := by
  match A with
  | .eq i j =>
    have e := Diag.quoteRenamed (Δ := Δ) xs (ZF.push i (ZF.push j id)) (template 0)
    rw [Diag.pairSlots] at e
    exact e.eqTrans (renderAtom 0 (by decide) _ _).symmEq
  | .mem i j =>
    have e := Diag.quoteRenamed (Δ := Δ) xs (ZF.push i (ZF.push j id)) (template 1)
    rw [Diag.pairSlots] at e
    exact e.eqTrans (renderAtom 1 (by decide) _ _).symmEq
  | .neg A => exact (fixedEq 8 (quote xs A)).eqTrans (renderNeg _).symmEq
  | .conj A B =>
    exact (fixedEq 9 (binaryComp .pairCode _ _ xs (quote xs A) (quote xs B))).eqTrans (renderJoin _ _).symmEq
  | .ex A =>
    rw [shapeTerm,extendNumerals]
    exact (fixedEq 10 (quote xs A)).eqTrans (renderExists _).symmEq
termination_by structural A

def assumption (k : Nat) := interpreted (.ex (ZF.Boundary.tower k))

def positiveGamma (k : Nat) :
    Proof Δ (.eq (gamma (k+1)) (.binary .nodeCode (ClosedUse.form (assumption k)) .zero)) :=
  mapTwo .nodeCode (quote (Fin.cases .zero (Fin.cases .zero Fin.elim0))
    (.ex (ZF.Boundary.tower k))).symmEq (.refl _)

def singletonTree (k : Nat) (ok : Proof Δ (.eq (.unary (refute (k+1)) p) .one)) :
    Proof Δ (certified (.unary (refutation (k+1)) p)
      (.binary .nodeCode (ClosedUse.form (assumption k)) .zero)) :=
  move (.refl _) (positiveGamma k).symmEq (refutationValid _ ok)

def pairTree (k : Nat) (ok : Proof Δ (.eq (.binary (check (k+1)) p a) .one)) :
    Proof Δ (certified (.binary (proofTree (k+1)) p a)
      (deniedCtx (rendered a) (.binary .nodeCode (ClosedUse.form (assumption k)) .zero))) :=
  move (.refl _) (mapTwo .nodeCode (.refl _) (positiveGamma k).symmEq) (proofTreeValid _ ok)

/-- The corresponding object contexts in the auxiliary sequent calculus. -/
def fromRefutation (k : Nat) (d : ZF.Script) (ok : refutes (k+1) d = true) :
    Der 0 0 [assumption k] :=
  ZF.ObjectTranslation.interpret interpreter d (Γ := ZF.Boundary.assumptions (k+1))
    (n := 0) ok (ZF.Boundary.scoped_assumptions _)

def fromProof (k : Nat) (d : ZF.Script) (A : ZF.Formula) (ok : proves (k+1) d A = true) :
    Der 0 0 [(interpreted A).neg,assumption k] := by
  have h := (Bool.and_eq_true _ _).mp ok
  have ctx : ZF.Script.ScopedContext 0 (A.neg :: ZF.Boundary.assumptions (k+1)) := by
    intro B mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact of_decide_eq_true h.1
    · exact ZF.Boundary.scoped_assumptions _ B m
  exact ZF.ObjectTranslation.interpret interpreter d h.2 ctx
end TimeTravelZF.Inaccessible.Theory.Compile
