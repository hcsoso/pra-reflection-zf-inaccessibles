import TimeTravelZF.CertificateRootPrice

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Layout
open Program Stopping PRLogic PRA Scan Assembly Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible Inaccessible.Induction Inaccessible.Induction.Provenance
open Deduction.Permanent.Merge.Reserve.History.Generate.Command
open Deduction.Permanent.Merge.Reserve
open Transfer.Funded (Model)
variable {n m r : Nat} {Δ : List (Formula n)}

open TreeScan.Travel.Reindex (compiledTable)
open Pattern (eval up Valid Matches Slots)
variable {k : Nat} {Γ : List (Formula 2)} {w : Term 2} {u : Nat → Term 2}

def arguments (k : Nat) (u : Nat → Term 2) : Slots 2 3 := fun d =>
  Fin.cases (u d) (Fin.cases (priced k (u d)) (Fin.cases (tableTerm (u d)) Fin.elim0))
def inputs (k : Nat) (M : Model) (p : Term n) : Fin 3 → Term n :=
  Fin.cases p (Fin.cases (.unary (M.fuel k) p) (Fin.cases (compiledTable (M.program k) p) Fin.elim0))
def slotsFor (k : Nat) (u : Nat → Term 2) :=
  Pattern.plug (Pattern.extend (Pattern.extend (arguments k u))) (pattern k)

def argumentsOk (k : Nat) (ok : ∀ d, Proof Γ (expression (Pattern.width w d) (u d))) :
    Valid Γ w (arguments k u) := by
  intro d i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j))) i
  · exact ok d
  · exact pricedOk k (ok d)
  · exact tableOk (ok d)

def slotsOk (k : Nat) (ok : ∀ d, Proof Γ (expression (Pattern.width w d) (u d))) :
    Valid Γ (.unary .succ (.unary .succ w)) (slotsFor k u) :=
  Pattern.plugOk (Pattern.extendOk (Pattern.extendOk (argumentsOk k ok))) (pattern k)

theorem argumentsMatch (k m : Nat) (M : Model) (p : Term n)
    (h : ∀ d, eval (two m M.sentence.code) (u d) = term (up p d)) :
    Matches (two m M.sentence.code) (arguments k u) (inputs k M p) := by
  intro d i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j))) i
  · exact h d
  · change _ = term (up (.unary (M.fuel k) p) d)
    simp only [Pattern.up,Term.rename_unary]
    exact applyEval (symbolEval k m M) (h d)
  · change _ = term (up (compiledTable (M.program k) p) d)
    simp only [Pattern.up,compiledTable,Term.rename_unary]
    exact tableEval M k (p := Pattern.up p d) (x := u d) (h d)

theorem twice (k : Nat) (M : Model) (p : Term n) :
    Pattern.lift (Pattern.lift (inputs k M p)) =
      actual k M p (compiledTable (M.program k) p) := by
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (fun j => Fin.elim0 j))))) i <;> simp only [Pattern.lift,inputs,actual,Fin.cases_zero,
      Fin.cases_succ,rise,Term.rename_unary,Term.rename] <;> rfl

theorem slotsMatch (k m : Nat) (M : Model) (p : Term n)
    (h : ∀ d, eval (two m M.sentence.code) (u d) = term (up p d)) :
    Matches (two m M.sentence.code) (slotsFor k u)
      (fun i => (pattern k i).subst (actual k M p (compiledTable (M.program k) p))) := by
  rw [← twice]
  exact Pattern.plugMatches (Pattern.extendMatches
    (Pattern.extendMatches (argumentsMatch k m M p h))) (pattern k)

end TimeTravelZF.Arithmetic.Certificate.Layout