import TimeTravelZF.CertificateSessionHistoryStartLaw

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
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}


open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open History History.Generate History.Generate.Command
open Arithmetic.Certificate.Parameter.Slot (packedCost)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register renaming pack → returnWord
open Arithmetic.Certificate.Parameter.ScanTable.FixedLookup.NumberGate.LiteralPass (remainingThree)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode renaming branch → queueBranch
variable {i pc x log labels tape w shelf ctx xs cs args vals certs φ : Term n}
set_option maxRecDepth 9000
set_option pp.maxSteps 180

namespace Final

structure LaunchRoom (k : Nat) (s : Slot 2) : Prop where
  geometry : Geometry.Fits k s
  transfer : LaunchScan.TransferRoom s
  fields : Slot.formulaPeak Procedure.fieldSchema < s.arity
  read : Slot.formulaPeak (StructuralStart.law k Term.var) < s.arity

def directFacts (room : LaunchRoom D.k slot)
    (h : Procedure slot Δ (D.branchSpec a i table pc x log labels tape w shelf ctx xs cs)) :
    let g := packed D.fuel D.k a
    Procedure slot Δ (StructuralStart.facts D.k g (reg D.k D.policy g i)
      table pc x log labels tape w shelf ctx xs cs) := by
  let g := packed D.fuel D.k a
  let v := reg D.k D.policy g i
  let σ : Fin 13 → Term n := Fin.cases g (Fin.cases v (Fin.cases table (Fin.cases pc
    (Fin.cases x (Fin.cases log (Fin.cases labels (Fin.cases tape (Fin.cases w (Fin.cases shelf
      (Fin.cases ctx (Fin.cases xs (Fin.cases cs Fin.elim0))))))))))))
  have gt := room.geometry.wide
  have passed := h.conjLeft.conjLeft.conjLeft.conjLeft.conjLeft.conjLeft
  have geom := (Geometry.inductionGeometry (Δ := Δ) room.geometry D.policy
    (.unary (packedCost D.fuel) a) a i).impElim passed
  have data := h.conjRight.conjRight.conjLeft.conjRight.conjRight.conjRight
  have tree := takeTree gt h.conjLeft
  exact (StructuralStart.applyAt room.read σ).impElim
    (join gt geom (join gt data.conjLeft (join gt data.conjRight.conjLeft tree)))

def directStart (room : LaunchRoom D.k slot)
    (h : Procedure slot Δ (D.branchSpec a (fst u) table pc x log labels tape w shelf ctx xs cs))
    (report : let g := packed D.fuel D.k a
              Procedure slot Δ (StructuralStart.report D.k g (reg D.k D.policy g (fst u))
                table pc x log labels tape w shelf ctx xs cs args vals certs φ)) :
    Procedure slot Δ (lateIdle D a table u).neg := by
  have gt := room.geometry.wide
  let origin := queueBranch pc x w ctx xs cs log shelf
  let t := returnWord (fst u) log labels tape w shelf args vals certs φ origin
  have load := putTree gt h.conjLeft report.conjLeft
  have q := Procedure.chainEq gt h.conjRight.conjRight.conjRight report.conjRight.conjRight.conjRight
  have data := h.conjRight.conjRight.conjLeft.conjRight.conjRight.conjRight
  have grade := data.conjRight.conjRight.conjLeft
  have ready : Procedure slot Δ (readyAt D.fuel D.site D.k D.init D.send D.reply D.scanner
      a (fst u) table log labels tape w shelf args vals certs φ origin) :=
    join gt load.conjLeft (join gt load.conjRight.conjRight (join gt grade
      (join gt report.conjRight.conjLeft (join gt report.conjRight.conjRight.conjLeft
        (Guarded.Return.supply gt q)))))
  have e : Procedure slot Δ (.eq t t) := .small gt (.refl _)
  exact startNow (D := D) (a := a) (table := table) (u := u) (t := t) gt
    (Procedure.first room.fields (Procedure.first room.fields e))
    (putReturn gt room.fields e ready)

def launchCapacity (k : Nat) : Capacity (LaunchRoom k) := by derive_capacity

def noDirect (room : LaunchRoom D.k slot) (a table u : Term n)
    (reg : Procedure slot Δ (D.registeredAt a table u))
    (idle : Procedure slot Δ (lateIdle D a table u)) :
    Procedure slot Δ (remainingThree D.scanner u) := by
  let t := snd (snd u)
  let pc := fst (Replay.headPair t)
  let x := snd (Replay.headPair t)
  let log := fst (Replay.books t)
  let labels := fst t
  let tape := fst (snd u)
  let w := fst (Replay.data t)
  let shelf := snd (Replay.books t)
  let ctx := fst (Replay.inputs t)
  let xs := snd (Replay.inputs t)
  let cs := fst (Replay.evidence t)
  let scope := fun r => TreeScan.enabled r D.scanner x ctx :: lateIdle D a table u :: D.registeredAt a table u :: Δ
  have base (r : Program 3) : Procedure slot (scope r)
      (D.branchSpec a (fst u) table pc x log labels tape w shelf ctx xs cs) :=
    .logical (.premise (.succ (.succ .zero)))
  have gt := room.geometry.wide
  refine .impElim (.impElim (.impIntro (.impIntro
    (join gt (.impIntro ?_) (join gt (.impIntro ?_) (.impIntro ?_))))) reg) idle
  · have h := base TreeScan.Inst.rule
    have en : Procedure slot (scope TreeScan.Inst.rule) (TreeScan.enabled TreeScan.Inst.rule D.scanner x ctx) := .logical (.premise .zero)
    have info := (directFacts room h).conjRight.conjRight.impElim (LaunchScan.instAt room.transfer en)
    exact (directStart (D := D) (u := u) room h info).impElim (.logical (.premise (.succ .zero)))
  · have h := base TreeScan.splitRule
    have en : Procedure slot (scope TreeScan.splitRule) (TreeScan.enabled TreeScan.splitRule D.scanner x ctx) := .logical (.premise .zero)
    have info := (directFacts room h).conjRight.conjLeft.impElim (LaunchScan.splitAt room.transfer en)
    exact (directStart (D := D) (u := u) room h info).impElim (.logical (.premise (.succ .zero)))
  · have h := base TreeScan.clashRule
    have en : Procedure slot (scope TreeScan.clashRule) (TreeScan.enabled TreeScan.clashRule D.scanner x ctx) := .logical (.premise .zero)
    have info := (directFacts room h).conjLeft.impElim (LaunchScan.clashAt room.transfer en)
    exact (directStart (D := D) (u := u) room h info).impElim (.logical (.premise (.succ .zero)))

end Final
end Session
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
