import TimeTravelZF.CertificateSessionHistoryStartBindings
import TimeTravelZF.CertificateSessionHistoryStartEntries
import TimeTravelZF.CertificateSessionHistoryStartBuilders

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Arithmetic.Certificate
open ScannerCode (fixedP)
open Pattern (eval numeralEval)
open Slot (Ports)
open History.Generate
variable {n : Nat} {slot : Slot 2} {Δ : List (Formula n)}
set_option maxHeartbeats 360000

namespace Session
namespace PhysicalLaunch

open Template (HistoryRow Ambient)
open Template.Standard (Admissible)
open Pattern (Slots)
open Uniform.Fields.LaunchLog (reads)
open Pattern.Standard (sat sound add)
variable {Ξ : List (Formula 2)} {S : Slot 2} {ρ : Fin 2 → Nat}
variable {w : Term 2} {τ : Slots 2 n} {G : Ambient Ξ w}
variable {f r : Program 3} {L : HistoryInduction.Language}

def renderRow (L : HistoryInduction.Language) (ok : S.Good Ξ) (v : Admissible Ξ τ w)
    (G : Ambient Ξ w) {A : Formula n} (h : Procedure S Δ A) :
    HistoryRow L Ξ w ((S.stack ok v G Δ).tail 0) (S.form τ A) := by
  rw [S.stackEq]
  exact Template.Row.history (h.run ok v G) L

theorem changeSymbol (τ : Slots 2 n) (x y z : Term n)
    (e : Pattern.eval ρ (S.code f) = Pattern.eval ρ (S.code (unpack (pack r)))) :
    Pattern.eval ρ (S.form τ (.eq (.ternary (unpack (pack r)) x y z) (.ternary r x y z))) =
      Pattern.eval ρ (S.form τ (.eq (.ternary f x y z) (.ternary r x y z))) := by
  let X := Formula.eq (S.code f) (S.code (unpack (pack r)))
  have a : Proof [X] X := .logical (.premise .zero)
  have b : Proof [X] (.eq (S.expr (τ 0) (.ternary (unpack (pack r)) x y z))
      (S.expr (τ 0) (.ternary f x y z))) :=
    mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode a.symmEq (.refl _)))
  have row : Proof [X]
      (.eq (S.form τ (.eq (.ternary (unpack (pack r)) x y z) (.ternary r x y z)))
        (S.form τ (.eq (.ternary f x y z) (.ternary r x y z)))) :=
    mapTwo .nodeCode (.refl _) (mapTwo .nodeCode b (.refl _))
  exact sound row ρ (add (fun _ h => nomatch h) e)

def equalityRow (L : HistoryInduction.Language) (ok : S.Good Ξ) (v : Admissible Ξ τ w)
    (G : Ambient Ξ w) (Δ : List (Formula n)) (room : PackRoom S)
    (lt : Slot.formulaPeak Procedure.fieldSchema < S.arity) (r : Program 3)
    (x y z : Term n) :=
  (renderRow (Δ := Δ) L ok v G (roundTrip room.base lt r x y z)).code

theorem interpreted (ok : S.Good Ξ) (v : Admissible Ξ τ w) (G : Ambient Ξ w)
    (Δ : List (Formula n)) (room : PackRoom S)
    (lt : Slot.formulaPeak Procedure.fieldSchema < S.arity) (x y z : Term n) (valid : sat ρ Ξ)
    (e : Pattern.eval ρ (S.code f) = Pattern.eval ρ (S.code (unpack (pack r)))) :
    reads ρ L w ((S.stack ok v G Δ).tail 0)
      (S.form τ (.eq (.ternary f x y z) (.ternary r x y z)))
      (equalityRow L ok v G Δ room lt r x y z) :=
  (reads.ofRow (renderRow (Δ := Δ) L ok v G (roundTrip room.base lt r x y z)) valid).shift rfl
    (changeSymbol τ x y z e)

variable {code : Term 2}

theorem ticketAt (ok : S.Good Ξ) (room : PackRoom S) (valid : sat ρ Ξ)
    (key : S.unarySymbols 7 = packCode code)
    (ticket : Pattern.eval ρ code = Pattern.eval ρ (S.code r)) :
    Pattern.eval ρ (S.code (dispatch S.arity room.wide)) =
      Pattern.eval ρ (S.code (unpack (pack r))) := by
  let X := Formula.eq code (S.code r)
  have good : S.Good (X :: Ξ) := fun i => PRA.under X (ok i)
  have e : Slot.compiled S (X :: Ξ) code r := .logical (.premise .zero)
  exact sound (ticketBinding room key room good e) ρ (add valid ticket)

theorem replyAtCode (ok : S.Good Ξ) (room : PackRoom S) (valid : sat ρ Ξ)
    (key : S.unarySymbols 8 = packCode code)
    (reply : Pattern.eval ρ code = Pattern.eval ρ (S.code r)) :
    Pattern.eval ρ (S.code (continuation S.arity room.wide)) =
      Pattern.eval ρ (S.code (unpack (pack r))) := by
  let X := Formula.eq code (S.code r)
  have good : S.Good (X :: Ξ) := fun i => PRA.under X (ok i)
  have e : Slot.compiled S (X :: Ξ) code r := .logical (.premise .zero)
  exact sound (replyBinding room key room good e) ρ (add valid reply)

end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
