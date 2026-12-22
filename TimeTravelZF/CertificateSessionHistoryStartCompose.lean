import TimeTravelZF.CertificateSessionHistoryStartInterpreted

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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric
open ScanTable.FixedLookup.NumberGate (off)
open Uniform.Fields.LaunchLog (combine)
set_option maxRecDepth 8192
set_option pp.maxSteps 130

/-- The two lower outputs use distinct argument lists. The ticket is
    computed before the physical action. The response is computed after. -/
def current (D : Session) (a u : Term n) (back : Program 3) : Call n :=
  let g := packed D.fuel D.k a
  let i := fst u
  let y := reg D.k D.policy g
  ⟨u,i,y (.unary .succ i),g,y i,.app back (Menu.arguments u i (y (.unary .succ i)) g (y i))⟩

namespace Call
variable (c : Call n)

def message := Travel.pair c.current (Menu.originAt c.u)
def order (offer : Program 3) := Term.ternary offer c.time c.message c.input

end Call

def condition (room : PackRoom S) (D : Session) (a u : Term n) (p : Program 2) (f r : Program 3) :=
  let c := current D a u (continuation S.arity room.wide)
  Formula.imp (.eq (c.order (dispatch S.arity room.wide)) (c.order f)) (c.rejects p r)

variable (room : PackRoom S) (lt : Slot.formulaPeak Procedure.fieldSchema < S.arity)
variable (ok : S.Good Ξ) (v : Admissible Ξ τ w) (G : Ambient Ξ w)
variable (D : Session) (a u : Term n) (p : Program 2)

def compose (L : HistoryInduction.Language)
    (law : Procedure S Δ (condition room D a u p f r))
    (fields : Slot.formulaPeak Procedure.fieldSchema < S.arity)
    (good : S.Good Ξ) (valid : Admissible Ξ τ w) (base : Ambient Ξ w) :=
  let c := current D a u (continuation S.arity room.wide)
  let left := equalityRow L good valid base Δ room fields f c.time c.message c.input
  let right := equalityRow L good valid base Δ room fields r
    (Travel.pair c.time c.current) (Travel.pair c.next (Menu.originAt u)) c.input
  combine L (combine L (renderRow L good valid base law).code left) right

theorem menuRead (law : Procedure S Δ (condition room D a u p f r))
    (fields : Slot.formulaPeak Procedure.fieldSchema < S.arity)
    (good : S.Good Ξ) (valid : Admissible Ξ τ w) (base : Ambient Ξ w)
    (live : sat ρ Ξ)
    (left : Pattern.eval ρ (S.code (dispatch S.arity room.wide)) =
      Pattern.eval ρ (S.code (unpack (pack f))))
    (right : Pattern.eval ρ (S.code (continuation S.arity room.wide)) =
      Pattern.eval ρ (S.code (unpack (pack r)))) :
    reads ρ L w ((S.stack good valid base Δ).tail 0) (S.form τ (off p u))
      (compose room D a u p L law fields good valid base) := by
  let c := current D a u (continuation S.arity room.wide)
  have h := reads.ofRow (renderRow L good valid base law) live
  have first := interpreted (L := L) good valid base Δ room fields c.time c.message c.input live left
  have second := interpreted (L := L) good valid base Δ room fields
    (Travel.pair c.time c.current) (Travel.pair c.next (Menu.originAt u)) c.input live right
  exact reads.combine (reads.combine h first) second

end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
