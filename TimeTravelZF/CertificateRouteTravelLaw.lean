import TimeTravelZF.CertificateRouteDynamicReturn
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Travel TreeScan.Travel.Agreement
open ProofTree.Depth Inputs Inputs.Archive Inputs.Archive.Links
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open NumericBridge (Matches quoted)
open NumericBridge renaming Position → Occurs
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
variable {n m : Nat} {Δ : List (Formula n)} {w z x y t g : Term n}
variable {xs : List (Term n)} {i j d : Nat} {A T : Signed.Formula}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded (field stamp logged fieldEq entryAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall (reference sourceEq)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (fieldsAt)
open Answers
variable {test : Program 1}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open ProofTree.Depth NumericBridge
variable {G : Tower.Site n} {u f c : Term n}
open Track.Batch (noteAt refAt)
open Inputs
variable {R : Formula n}
variable {D : Tower.PairData n}
open TimeTravelZF.Inaccessible.Deduction.Permanent
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch (Roofs.execute)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least (Initial.physicalPair)
open Stopping
variable {k : Nat} {N p b a l r : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch (Roofs.write Roofs.tick)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History (Header Row ready)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate (Command.pointer)
variable {tab : Term n} {cfg : Header n} {src : Row n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch
open Deduction Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth (pageFuel)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth (Loaded.quoteRank)
open Nested.Shelf.Store (pageOf)
open Travel.Funding (required)
variable {v q : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected (identifyPage)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection (Service.mode Service.large Service.Regular.clear)
open Nested.Shelf (note)
open Cert.Vault.Special.Support.Check (which)



namespace Frozen

def enabledDynamic (k : Nat) (cfg : Header n) (src : Row n) (c price : Term n) :=
  let dst := targetRow k cfg src c
  Formula.conj (arrival k cfg src c)
    (.conj (.eq (History.Generate.Command.pointer dst.board) .zero)
      (.conj (Internal.lower (width k dst.board) .one)
        (Internal.lower (Frame.fuel dst.board) price)))

def awakenDynamic {j₀ : Term n} (old : Proof Δ (History.ready k cfg src))
    (grade : Proof Δ (Internal.lower src.grade .one))
    (call : Proof Δ (returning k cfg.budget tab g src u f x c))
    (keyOk : Proof Δ (.eq (key (address c)) (plus (.numeral 10) j₀)))
    (paid : Proof Δ (Internal.lower (pageBalance (address c)) t)) :
    Proof Δ (enabledDynamic k cfg src c t) := by
  let q := packetAt cfg c
  exact .conjIntro (travelFloor old grade call)
    (.conjIntro (restoredPinOffset q call keyOk) (.conjIntro (restoredWidth q call)
      (restoredFuelDynamic q call paid)))

def travelLaw (k : Nat) : Formula 25 :=
  let h : Header 25 := ⟨.var 0,.var 1,.var 2,.var 3,.var 4,.var 5⟩
  let r : Row 25 := ⟨.var 6,.var 7,.var 8,.var 9,.var 10,.var 11,.var 12,
    .var 13,.var 14,.var 15,.var 16⟩
  let c : Term 25 := .var 22
  Formula.imp (History.ready k h r) (.imp (Internal.lower r.grade .one)
    (.imp (returning k h.budget (.var 17) (.var 18) r (.var 19) (.var 20) (.var 21) c)
      (.imp (.eq (key (address c)) (plus (.numeral 10) (.var 23)))
        (.imp (Internal.lower (pageBalance (address c)) (.var 24))
          (enabledDynamic k h r c (.var 24))))))

def travelProof (k : Nat) : Proof [] (travelLaw k) := by
  let h : Header 25 := ⟨.var 0,.var 1,.var 2,.var 3,.var 4,.var 5⟩
  let r : Row 25 := ⟨.var 6,.var 7,.var 8,.var 9,.var 10,.var 11,.var 12,
    .var 13,.var 14,.var 15,.var 16⟩
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_))))
  exact awakenDynamic (k := k) (cfg := h) (src := r) (tab := .var 17) (g := .var 18)
    (u := .var 19) (f := .var 20) (x := .var 21) (c := .var 22) (j₀ := .var 23) (t := .var 24)
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

open Arithmetic.Certificate.Parameter (Slot Procedure)

def travelProcedure (k : Nat) {slot : Slot 2}
    (bound : Slot.formulaPeak (travelLaw k) < slot.arity) (σ : Fin 25 → Term n) :
    Procedure slot Δ ((travelLaw k).subst σ) :=
  .fixed σ (travelProof k) bound

end Frozen
end TimeTravelZF.Inaccessible.Induction.Provenance