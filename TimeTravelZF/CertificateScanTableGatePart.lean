import TimeTravelZF.CertificateScanTableReply
import TimeTravelZF.BoundaryTIProvenanceFrozenCombined

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {i j x y z : Term n}
set_option maxHeartbeats 600000
set_option pp.maxSteps 330

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.UnaryRead (gateResult evaluate live)
open Script.Scan
variable {q : Program 3} {g : Term n}

open Dynamic.Session.Prune (branch negative)
open Inaccessible.Induction.Transfer.Index (legacy)
variable {a b outer : Program 3}

open Inaccessible.Induction.Transfer
open Inaccessible.Induction.Provenance
open Inaccessible.Theory.Compile.TowerReplay (rules)
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer (ControllerSite.At)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection (Replay.headPair Replay.inputs Replay.data)
namespace FixedLookup
variable {u : Term n} {k : Nat}

open SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.Blocked (numberWitness)
open Numeric.Menu (Key)
open FixedBook (full)

open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Grid Lowering

namespace NumberGate
variable {p t : Program 2} {a : Key}


open SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table
open Inaccessible.Induction.Transfer.Funded (Model)
open Dynamic.Session.Prune (others)
variable {sites : List (Aux.F × Aux.Num)} {M : Model} {init : Program 1} {send : Program 3}


variable {book : Inaccessible.Induction.Transfer.Book}
variable {rest scanner : Program 3}
open Frozen.Registers (Listed)
open Blocked

/-- A path in the binary tree of menu tests. Its action is contravariant
because the last register supplies a negative test. -/
structure Part (p t : Program 2) where
  pull : ∀ {s : Slot 2} {m : Nat} {Ξ : List (Formula m)} {z : Term m},
    3 < s.arity → Procedure s Ξ (fires t z).neg → Procedure s Ξ (fires p z).neg

def Part.thenAt {v : Program 2} (l : Part p t) (r : Part t v) : Part p v :=
  ⟨fun gt h => l.pull gt (r.pull gt h)⟩

def Part.front (p t : Program 2) : Part p (combine p t) :=
  ⟨fun gt h => (eitherOff gt h).conjLeft⟩

def Part.back (p t : Program 2) : Part t (combine p t) :=
  ⟨fun gt h => (eitherOff gt h).conjRight⟩

def Part.subgate (path : Part p t) (gt : 3 < slot.arity)
    (h : Procedure slot Δ (off t u)) : Procedure slot Δ (off p u) :=
  toGate gt (path.pull gt (quiet gt h))

variable {K : Type} (bottom : Entry sites M k init send scanner)
    (load : K → Entry sites M k init send scanner)

def atBase (rows : List K) : Part bottom.key (Indexed.build bottom load rows).key := by
  match rows with
  | [] => exact ⟨fun _ h => h⟩
  | r :: rs =>
    exact (atBase rs).thenAt (Part.back (load r).key (Indexed.build bottom load rs).key)
termination_by structural rows

def atRow [DecidableEq K] (rows : List K) {r : K} (mem : r ∈ rows) :
    Part (load r).key (Indexed.build bottom load rows).key := by
  match rows with
  | [] => exact False.elim (List.not_mem_nil mem)
  | a :: rs =>
    by_cases eq : r = a
    · subst r
      exact Part.front (load a).key (Indexed.build bottom load rs).key
    · exact (atRow rs ((List.mem_cons.mp mem).resolve_left eq)).thenAt
        (Part.back (load a).key (Indexed.build bottom load rs).key)
termination_by structural rows

open Blocked.ArithmeticLeaf (compile single)

def stockBase (root : Entry sites M k init (Numeric.ArithmeticLeaf.extra rest) scanner)
    (rows : List Stock.Entry) (ok : Stock.Valid rows) :
    Part root.key (compile root rows ok).entry.key := by
  match rows with
  | [] => exact ⟨fun _ h => h⟩
  | r :: rs =>
    have good : Stock.Valid rs := fun e h => ok e (List.mem_cons_of_mem r h)
    exact (stockBase root rs good).thenAt (Part.back
      (single (sites₀ := sites) M k init rest scanner r (ok r (List.mem_cons_self ..))).entry.key
      (compile root rs good).entry.key)
termination_by structural rows

end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
