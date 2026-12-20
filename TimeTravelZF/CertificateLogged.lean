import TimeTravelZF.CertificateInspect

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.FamilyCode
open Program Stopping PRLogic PRA Scan Assembly Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible Inaccessible.Induction Inaccessible.Induction.Provenance
open Deduction.Permanent.Merge.Reserve.History.Generate.Command
open Deduction.Permanent.Merge.Reserve
open Transfer.Funded (Model)
variable {n m r : Nat} {Δ : List (Formula n)}
open Layout (scheme slotsFor)
variable {k : Nat} {u : Nat → Term 2} {w a b c : Term 2} {Γ : List (Formula 2)}

open TreeScan.Travel.Agreement
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest

open Pattern (eval consEval numeralEval)
variable {σ : Pattern.Slots 2 29} {g : Term 2}

def presence : Formula 30 := TreeScan.Travel.mem (.var 11) (.var 0)
def cost : Formula 30 :=
  match Inaccessible.Induction.Provenance.funded (.zero 1) (.var (n := 30) 0) with
  | .imp _ v => v
  | _ => .falsum

def inspectAtom (g : Term 2) (σ : Pattern.Slots 2 29) :=
  let s := Pattern.extend σ 0
  equals (appCode (.numeral 2) (inspectCode g)
    (cons (s 0) (cons (Pattern.expr s .zero) .zero))) (Pattern.expr s .one)

def inspectAtomOk (ok : Pattern.Valid Γ w σ) (h : Proof Γ (symbolOk .one g)) :
    Proof Γ (well (.unary .succ w) (inspectAtom g σ)) := by
  have r := Pattern.extendOk ok
  exact equalsOk (applicationOk (inspectOk h)
    (consArgs (r 0 0) (consArgs (Pattern.exprProof _ (r 0) .zero) (nilArgs _))))
    (Pattern.exprProof _ (r 0) .one)

theorem inspectAtomEval (σ : Pattern.Slots 2 29) {ρ : Fin 2 → Nat} {test : Program 1}
    (eq : eval ρ g = program test) :
    eval ρ (inspectAtom g σ) =
      eval ρ (Pattern.form (Pattern.extend σ) (Provenance.prior test (.var 0))) := by
  let s := Pattern.extend σ 0
  let f := fun j : Term 2 => equals (appCode (.numeral 2) j
    (cons (s 0) (cons (Pattern.expr s .zero) .zero))) (Pattern.expr s .one)
  change eval ρ (f (inspectCode g)) = eval ρ (f (.numeral (program (oldTest test))))
  simp only [f,equals,appCode,consEval,numeralEval,inspectEval eq]

def logged (σ : Pattern.Slots 2 29) (g a : Term 2) :=
  cons (.numeral 4) (arrow (Pattern.form (Pattern.extend σ) presence)
    (arrow (Assembly.neg (inspectAtom g σ)) a))

def loggedOk (ok : Pattern.Valid Γ w σ) (h : Proof Γ (symbolOk .one g))
    (r : Proof Γ (well (.unary .succ w) a)) : Proof Γ (well w (logged σ g a)) :=
  allOk (arrowOk (Pattern.formProof (Pattern.extendOk ok) presence)
    (arrowOk (negOk (inspectAtomOk ok h)) r))

theorem loggedEval (σ : Pattern.Slots 2 29) {ρ : Fin 2 → Nat} {test : Program 1}
    (eq : eval ρ g = program test) (A : Formula 30)
    (r : eval ρ a = eval ρ (Pattern.form (Pattern.extend σ) A)) :
    eval ρ (logged σ g a) =
      eval ρ (Pattern.form σ (.all (.imp presence (.imp (Provenance.prior test (.var 0)).neg A)))) := by
  simp only [logged,Assembly.neg,Pattern.form,Formula.neg,arrow,consEval,inspectAtomEval σ eq,r]

end TimeTravelZF.Arithmetic.Certificate.FamilyCode