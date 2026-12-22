import TimeTravelZF.CertificateSessionMinimumSeedSwitchCollect

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 520000

namespace Session
variable {D : Session}

namespace PhysicalLaunch
variable {d : Nat}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric
open ScanTable.FixedLookup.NumberGate (fires combine evaluateGate off toGate quiet)
set_option maxRecDepth 8192
set_option pp.maxSteps 150


open ScanTable.FixedLookup.NumberGate (args)


open ScanTable.FixedLookup
namespace Switch



namespace Visible
open Arithmetic.Certificate
open Uniform.Fields.SeedScanner
open Scan Assembly
open Slot (compiled termPeak)
open Pattern (substNum substCons substExpr substArgs)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (HistoryRow pairMove)
open ScanTable.LaunchCode (mainCode auxCode)
open HistoryInduction (Language)
variable {L : Language} {Γ : List (Formula 2)}
variable {τ : Fin 6 → Term 2} {count e q w g i : Term 2}
set_option maxHeartbeats 950000

open Pattern (Slots)
open Template.Standard (Admissible)
variable {σ : Slots 2 n} {p : Program 2} {f : Program 3} {gate reply : Term 2}

def fields (c : Call n) : Fin 6 → Term n :=
  Fin.cases c.u (Fin.cases c.time (Fin.cases c.next
    (Fin.cases c.input (Fin.cases c.current (Fin.cases c.answer Fin.elim0)))))

def values (S : Slot 2) (σ : Slots 2 n) (c : Call n) :=
  S.plug σ (fields c) 0

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming tagged → taggedWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode renaming branch → queueBranch

theorem rejectSub (c : Call n) (p : Program 2) (f : Program 3) :
    (call.rejects p f).subst (fields c) = c.rejects p f := by
  have hx : (fun i => (call.inputs i).subst (fields c)) = c.inputs := by
    funext i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j))) i
    · exact (Term.subst_binary (fields c) .pairCode call.time call.current)
    · change ((Travel.pair call.next (Menu.originAt call.u)).subst _) = _
      simp only [Menu.originAt,queueBranch,taggedWord,Term.subst_binary,
        Term.subst_unary,Travel.pair,Read.subject,Read.context,Replay.data,Replay.headPair,
        Replay.inputs,Replay.books,Replay.evidence,fst,snd,History.numberSubst]
      rfl
    · rfl
  simp only [Call.rejects,Call.returns,Formula.subst,Term.subst,hx,off,Formula.neg,Term.subst_unary,Term.subst_one]
  rfl

def normalized (room : Room slot) (σ : Slots 2 n) (c : Call n)
    (a : compiled slot Γ gate p) (b : compiled slot Γ reply f) :
    Proof Γ (.eq (statement (values slot σ c) gate reply) (slot.form σ (c.rejects p f))) := by
  rw [← rejectSub c p f,← slot.plugForm]
  exact agree (τ := values slot σ c) room a b

def asSingle (room : Room slot) (σ : Slots 2 n) (c : Call n)
    {reader entry : Program 3} {r : Engines}
    (scan : compiled slot Γ q reader)
    (item : compiled slot Γ (r.item count e i) entry)
    (leaf : compiled slot Γ (Respond.single r count e i) f) :
    Proof Γ (.eq (single (values slot σ c) r count e q i)
      (slot.form σ (c.rejects (key reader entry) f))) :=
  normalized room σ c (Code.keyCode room.code scan item) leaf

def asStage (room : Room slot) (σ : Slots 2 n) (c : Call n)
    {reader tests tail : Program 3} {r : Engines} {extra : Program 3} {gt : 3 < d}
    (scan : compiled slot Γ q reader) (bottom : compiled slot Γ (.numeral (program extra)) tail)
    (menu : compiled slot Γ (r.value extra count count e) tests)
    (all : compiled slot Γ (Respond.value gt r count count e q) f) :
    Proof Γ (.eq (stage (values slot σ c) gt r extra count e q count)
      (slot.form σ (c.rejects (active reader tail tests) f))) :=
  normalized room σ c (Code.activeCode room.code scan bottom menu) all

def fromCall (σ : Slots 2 n) (c : Call n) (ok : slot.Good Γ) (v : Admissible Γ σ w)
    (ctx : Proof Γ (envOk w g)) (a : Proof Γ (symbolOk (.numeral 3) q)) :
    Ready Γ w g q (values slot σ c) :=
  ⟨ctx,a,(slot.plugOk ok v (fields c)).valid 0⟩

end Visible

end Switch
end PhysicalLaunch
end Session
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
