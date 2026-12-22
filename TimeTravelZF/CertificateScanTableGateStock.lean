import TimeTravelZF.CertificateScanTableGateRegister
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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TreeScan.Travel.Agreement.ProofTree.Depth
open Numeric.ArithmeticLeaf (Action indexKey decodeKey decode_key)

open Blocked.ArithmeticLeaf (compile single inStock libraryStock validStock)

def stockAt (root : Entry sites M k init (Numeric.ArithmeticLeaf.extra rest) scanner)
    (rows : List Stock.Entry) (ok : Stock.Valid rows) (z : Stock.Entry) (mem : z ∈ rows) :
    Part (single (sites₀ := sites) M k init rest scanner z (ok z mem)).entry.key
      (compile root rows ok).entry.key := by
  match rows with
  | [] => exact False.elim (List.not_mem_nil mem)
  | e :: rs =>
    have good : Stock.Valid rs := fun x h => ok x (List.mem_cons_of_mem e h)
    by_cases agree : indexKey z = indexKey e
    · have eq := (decode_key z (ok z mem)).symm.trans
        ((congrArg decodeKey agree).trans (decode_key e (ok e (List.mem_cons_self ..))))
      subst z
      exact Part.front (single (sites₀ := sites) M k init rest scanner e (ok e mem)).entry.key
        (compile root rs good).entry.key
    · have tail := (List.mem_cons.mp mem).resolve_left (fun h => agree (congrArg indexKey h))
      exact (stockAt root rs good z tail).thenAt (Part.back
        (single (sites₀ := sites) M k init rest scanner e (ok e (List.mem_cons_self ..))).entry.key
        (compile root rs good).entry.key)
termination_by structural rows

def arithmeticTest (Γ : Aux.Ctx) : Aux.Tree → Option (Program 2)
  | .calculate a b eqn => some ((Action.computeEq a b).siteKey Γ eqn)
  | .rowEq a b idx eqn => some ((Action.row a b idx).siteKey Γ eqn)
  | _ => none

def arithPart (root : Entry sites M k init (Numeric.ArithmeticLeaf.extra rest) scanner)
    {s : Site} (loc : Listed k book s) (eq : arithmeticTest s.gamma s.tree = some p) :
    Part p (compile root (libraryStock book k) (validStock book k)).entry.key := by
  obtain ⟨t,o,m,Γ⟩ := s
  cases t <;> simp only [arithmeticTest,Option.some.injEq] at eq <;> try contradiction
  all_goals
    subst p
    exact stockAt root _ (validStock book k) _ (inStock loc rfl)

def arithCovered (p : Program 2) :=
  ∀ {e : Index.Key} {t : Program 2}, e ∈ lastSites →
    arithmeticTest (target e).gamma (target e).tree = some t → Part t p

open Blocked.Complete (stock stage10)
def stockCovered (root : Entry (Volume.sites book) M k init (Numeric.LeastLeaf.chain k rest) scanner) :
    arithCovered (stock root).entry.key := by
  intro e t mem eq
  obtain ⟨j,path⟩ := e
  exact arithPart (book := book) (rest := (Numeric.GraphLeaf.graph (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest)))))))) (stage10 root)
    (.fixed (Index.readValid (registered mem)).1) eq

end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
