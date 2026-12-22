import TimeTravelZF.CertificateSessionHistoryStartArms

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 520000

namespace Session
variable {D : Session}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming tagged → taggedWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming switchAt → selectTag
namespace PhysicalLaunch
variable {d : Nat}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (roofTicket)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode renaming branch → queueBranch
open ScanTable.FixedLookup.NumberGate (fires combine evaluateGate off toGate quiet)
set_option maxRecDepth 8192
set_option pp.maxSteps 150


open History History.Generate History.Generate.Command
open Script.Scan TreeScan.Travel.Grid TreeScan.Travel.Agreement TreeScan.Travel.Agreement.ProofTree Stopping
open Inputs Inputs.Archive Inputs.Archive.Links
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected
variable {i g b l r sz : Term n} {selector rest back : Program 3}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (roofEq)
open TagChoice (pairOrder)

def roofLaw (i v g q : Term n) :=
  Formula.eq (.ternary roofTicket i (Travel.pair v q) g) (pairOrder v)

def roofSchema : Formula 4 := roofLaw (.var 0) (.var 1) (.var 2) (.var 3)

def drawAt (lt : Slot.formulaPeak roofSchema < slot.arity) (i v g q : Term n) :
    Procedure slot Δ (roofLaw i v g q) := by
  let σ : Fin 4 → Term n := Fin.cases i (triple v g q)
  have proof : Proof [] roofSchema := roofEq _ _ _ _
  have h : Procedure slot Δ (roofSchema.subst σ) := .fixed σ proof lt
  have sub : roofSchema.subst σ = roofLaw i v g q := by
    simp only [roofSchema,roofLaw,Formula.subst,Term.subst_ternary,
      Term.subst]
    (subst_formulas pairOrder Travel.pair)
    all_goals simp only [Generate.decode,fst,snd,Term.subst_unary,Term.subst]
    all_goals rfl
  rw [sub] at h
  exact h

def opPeak (d : Nat) (tags : List Nat) :=
  tags.foldr (fun j r => max (Slot.formulaPeak (opSchema d j)) r) 0

def selectRoof {tags : List Nat} (gt : 3 < slot.arity) (lt : opPeak d tags < slot.arity) (hit : d ∈ tags)
    (cell : Procedure slot Δ (WidthScan.atom d (Read.subject u))) (f : Program 3) (i v g : Term n) :
    let w := Travel.pair v (Menu.originAt u)
    Procedure slot Δ (.eq (.ternary (GraphLeaf.install f tags) i w g) (.ternary roofTicket i w g)) := by
  match tags with
  | [] => exact False.elim (List.not_mem_nil hit)
  | j :: tail =>
    have peak : max (Slot.formulaPeak (opSchema d j)) (opPeak d tail) < slot.arity := lt
    obtain ⟨head,more⟩ := Nat.max_lt.mp peak
    by_cases e : d = j
    · subst j
      exact takeOpcode gt head cell _ _ i v g
    · exact .chainEq gt (skipOpcode gt head e cell _ _ i v g)
        (selectRoof gt more ((List.mem_cons.mp hit).resolve_left e) cell f i v g)
termination_by structural tags

def passRoof {tags : List Nat} (gt : 3 < slot.arity) (lt : opPeak d tags < slot.arity) (miss : d ∉ tags)
    (cell : Procedure slot Δ (WidthScan.atom d (Read.subject u))) (f : Program 3) (i v g : Term n) :
    let w := Travel.pair v (Menu.originAt u)
    Procedure slot Δ (.eq (.ternary (GraphLeaf.install f tags) i w g) (.ternary f i w g)) := by
  match tags with
  | [] => exact .small gt (.refl _)
  | j :: tail =>
    have peak : max (Slot.formulaPeak (opSchema d j)) (opPeak d tail) < slot.arity := lt
    obtain ⟨head,more⟩ := Nat.max_lt.mp peak
    have ne : d ≠ j := fun e => miss (List.mem_cons.mpr (Or.inl e))
    exact .chainEq gt (skipOpcode gt head ne cell _ _ i v g)
      (passRoof gt more (fun h => miss (List.mem_cons_of_mem _ h)) cell f i v g)
termination_by structural tags

structure DrawRoom (d : Nat) (tags : List Nat) (slot : Slot 2) : Prop extends ArmRoom d slot where
  draw : Slot.formulaPeak roofSchema < slot.arity
  select : opPeak d tags < slot.arity

def drawCapacity (d : Nat) (tags : List Nat) : Capacity (DrawRoom d tags) := by derive_capacity


end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
