import TimeTravelZF.CertificateScanTableLookupBind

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


open Dynamic.Session.Prune (others)

theorem finalSubset : finalSites ⊆ Index.entries :=
  fun _ h => fixedSubset (List.mem_filter.mp h).1

theorem keyAt {s : Site} {a : Key} (eq : numberKey s = some a) :
    a ∈ Numeric.Menu.atSite s := by
  obtain ⟨t,o,m,Γ⟩ := s
  cases t <;> simp only [numberKey,Option.some.injEq] at eq <;> try contradiction
  all_goals subst a; exact List.mem_cons_self ..

theorem keysCovered (book : Inaccessible.Induction.Transfer.Book) (k : Nat)
    {es : List Index.Key} (sub : es ⊆ Index.entries) :
    keysOf es ⊆ Volume.numbers book k := by
  intro a mem
  obtain ⟨⟨j,p⟩,hit,eq⟩ := List.mem_filterMap.mp mem
  exact Volume.fixedNumeric book (Index.readValid (sub hit)).1 (keyAt eq)

def remainingLaw (r b : Program 3) (u : Term n) :=
  Formula.imp (others (full r b) u) (.imp (outerMiss r b u)
    (.imp (noNumbers (full r b) u (keysOf finalSites))
      (.imp (absent u (ordinary finalSites)) (result r u))))

def reduceNumbers (room : Room slot) (r b : Program 3)
    (bound : Slot.formulaPeak (numbersLaw finalSites (.var (n := 1) 0)) < slot.arity)
    (u : Term n) : Procedure slot Δ (.imp (obligation r b u) (remainingLaw r b u)) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_))))
  refine .impElim (.impElim (.impElim (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))) (.logical (.premise (.succ (.succ .zero))))) ?_
  exact .impElim (.impElim (numbersAt finalSites finalSubset bound u)
    (pullNumbers room r b _ (.logical (.premise (.succ .zero))))) (.logical (.premise .zero))


end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
