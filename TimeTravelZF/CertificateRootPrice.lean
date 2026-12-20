import TimeTravelZF.CertificateLayout

set_option autoImplicit false
set_option maxHeartbeats 40000
namespace TimeTravelZF.Arithmetic.Certificate.Layout
open Program Stopping PRLogic PRA Scan Assembly Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible Inaccessible.Induction Inaccessible.Induction.Provenance
open Deduction.Permanent.Merge.Reserve.History.Generate.Command
open Deduction.Permanent.Merge.Reserve
open Transfer.Funded (Model)
variable {n m r : Nat} {Δ : List (Formula n)}

open TreeScan.Travel.Reindex (compiledTable)
open Pattern (eval consEval numeralEval up)
variable {k : Nat} {x w : Term 2}

def symbol (k : Nat) := Term.binary (Fuel.price k) (.var (n := 2) 0) (.var 1)
def applyOne (u x : Term 2) := appCode .one u (cons x .zero)
def priced (k : Nat) (x : Term 2) := applyOne (symbol k) x
def next (x : Term 2) := applyOne (.numeral (program .succ)) x
def amount (k : Nat) (x : Term 2) := next (next (priced k x))
def tableTerm (x : Term 2) :=
  applyOne (.numeral (program tableCode)) (applyOne (.numeral (program (.proj (0 : Fin 1)))) x)

def pricedOk {Γ : List (Formula 2)} (k : Nat) (h : Proof Γ (expression w x)) :
    Proof Γ (expression w (priced k x)) :=
  applicationOk (Fuel.priceOk k _ _) (consArgs h (nilArgs w))
def amountOk {Γ : List (Formula 2)} (k : Nat) (h : Proof Γ (expression w x)) :
    Proof Γ (expression w (amount k x)) :=
  appOne .succ (appOne .succ (pricedOk k h))
def tableOk {Γ : List (Formula 2)} (h : Proof Γ (expression w x)) :
    Proof Γ (expression w (tableTerm x)) :=
  appOne tableCode (appOne (.proj 0) h)

theorem applyEval {ρ : Fin 2 → Nat} {u : Term 2} {f : Program 1} {p : Term n}
    (a : eval ρ u = program f) (h : eval ρ x = term p) :
    eval ρ (applyOne u x) = term (.unary f p) := by
  rw [applyOne,appCode,consEval,consEval,consEval,consEval,a,h]
  rfl

theorem generic (p : Program 2) (m e : Nat) :
    eval (two m e) (.binary p (.var 0) (.var 1)) = p.eval (two m e) := by
  change p.eval (Fin.cases m (Fin.cases e Fin.elim0)) = _
  rfl

theorem symbolEval (k m : Nat) (M : Model) :
    eval (two m M.sentence.code) (symbol k) = program (M.fuel k) :=
  (generic (Fuel.price k) m M.sentence.code).trans (Fuel.priceEval m M k)

theorem amountEval (k m : Nat) (M : Model) {p : Term n}
    (h : eval (two m M.sentence.code) x = term p) :
    eval (two m M.sentence.code) (amount k x) = term (Launch.amount (.unary (M.fuel k) p)) :=
  applyEval (f := .succ) (numeralEval _ _) (applyEval (f := .succ) (numeralEval _ _)
    (applyEval (symbolEval k m M) h))

theorem tableEval (M : Model) (k : Nat) {ρ : Fin 2 → Nat} {p : Term n}
    (h : eval ρ x = term p) :
    eval ρ (tableTerm x) = term (compiledTable (M.program k) p) :=
  applyEval (f := tableCode) (numeralEval _ _) (applyEval (f := M.program k) (numeralEval _ _) h)

end TimeTravelZF.Arithmetic.Certificate.Layout