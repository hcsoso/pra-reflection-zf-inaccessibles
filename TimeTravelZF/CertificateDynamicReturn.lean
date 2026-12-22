import TimeTravelZF.CertificateDynamicLoad

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate Launch.BankSeed.Numerals
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000

open Inaccessible.Induction.Transfer.Funded
open Travel.Funding (depth demand required)
open Theory.Compile (asserted)
open Script.Scan
variable {M : Model} {p data : Term n}

variable {src : Row n} {labels extra u : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (twin carriedAt cargo cargoReply carryCycle extendShelf filesAt filtered)
open TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected renaming localSite → packedSite
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected renaming localSite → sourceSite
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller (Labels.baseCode)
open Frozen (contents)
variable {tab pc x w₀ ctx shelf tape aux : Term n} {scanner : Program 3}
open TimeTravelZF.PackedEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming records → activeRecords
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller renaming strategy → runningPolicy
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming rows → seedRows
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open Frozen (rowSpec subRowSpec running mounted loaded stored)
variable {N log vs cs : Term n} {init : Program 1} {emit decide rest back : Program 3}

namespace Dynamic
open Arithmetic.Certificate.Symbolic (file journal)
open Arithmetic.Certificate.Parameter.Slot (packedCost)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth (fundedPages)
variable {f : Program 1}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing renaming stored → fixedStore
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open Arithmetic.Certificate.FamilyCode renaming left → takeL, right → takeR
variable {site : Program 1}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Synthesis renaming request → requestWord
open Frozen (requestInit resumeAt)
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block renaming queued → queueAt
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit (supplied)
open Guarded.Return (Room members supply firstPair command commandSchema)
variable {φ : Term n}

open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Redirect renaming outputs → redirectOutputs

/-- A virtual request is justified by its two physical observations. The
    first component of Redirect.outputs is a selector equality. Neither
    command consumer uses that component, so the selector is immaterial. -/
def observedSupply (k : Nat) (init : Program 1) (rest fallback : Program 3) (g i q : Term n) :=
  Formula.imp (.neg (.eq (queueAt k init (runAt k rest) (replyAt k fallback) g i) q))
    (takeR (redirectOutputs k init rest fallback (.zero 3) g i q))

def observeSupplied {i q : Term n} (gt : 3 < slot.arity)
    (h : Procedure slot Δ (supplied k init rest back g i q)) :
    Procedure slot Δ (observedSupply k init rest back g i q) :=
  .impElim (.small gt (.impIntro (.impIntro
    (.conjRight (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))) h

def readyAt (f site : Program 1) (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels tape w shelf args vals certs φ origin : Term n) :=
  let run := runAt k rest
  let back := replyAt k fallback
  let pol := runningPolicy k init (tickets k run) (updatesAt back)
  let h := packed f k a
  let load := loadedAt f site k init run back scanner a i table log labels tape w shelf args vals certs
  Formula.conj (takeL load) (.conj (takeR (takeR load))
    (.conj (Internal.lower (now k pol h i).grade .one)
    (.conj (Travel.mem args (Exit.neg φ)) (.conj (Travel.mem args φ)
      (observedSupply k init rest fallback h i (requestWord args certs φ log shelf origin))))))

def resumeAt (f site : Program 1) (k : Nat) (rest fallback scanner : Program 3)
    (p : Term n) (src : Row n) (tab g labels tape w shelf vs certs φ orig : Term n) :=
  let ctx := twin (Exit.neg φ) φ
  let aux := requestWord ctx certs φ g shelf orig
  let a := Travel.pair p (contents src labels g aux)
  readyAt f site k requestInit rest fallback scanner a .zero tab g labels tape w shelf ctx vs certs φ orig

def request (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (bound : Slot.formulaPeak (commandSchema k) < slot.arity)
    (f : Program 1) (run back : Program 3) (p : Term n) (src : Row n) (labels g aux : Term n) :
    let a := Travel.pair p (contents src labels g aux)
    let h := packed f k a
    Procedure slot Δ (.eq (queueAt k requestInit run back h .zero) aux) := by
  let a := Travel.pair p (contents src labels g aux)
  let h := packed f k a
  exact .chainEq gt (.second lt (.small gt (firstPair k run back h)))
    (command bound (.unary (packedCost f) a) p (Generate.encode src) labels g aux)

def resumeRows (room : Guarded.Return.Room k slot) (rest fallback : Program 3)
    (available₀ : Procedure slot Δ (available k (History.header (startInput f k p)) src labels))
    (grade : Procedure slot Δ (.eq src.grade .one))
    (data : Procedure slot Δ (cargoAt f scanner p k (History.header (startInput f k p)).budget
      tab src.log src.board labels tape log shelf))
    (sites : Procedure slot Δ (oldSites site log))
    (items : Procedure slot Δ (seedRows k (History.header (startInput f k p)).budget tab src.log src.board
      log labels tape w₀ (twin (Exit.neg φ) φ) vs cs))
    (orig : Term n) :
    Procedure slot Δ (resumeAt f site k rest fallback scanner p src tab log labels tape w₀ shelf vs cs φ orig) := by
  let run := runAt k rest
  let back := replyAt k fallback
  let aux := requestWord (twin (Exit.neg φ) φ) cs φ log shelf orig
  let pol := runningPolicy k requestInit (tickets k run) (updatesAt back)
  have journal := Entries.Variable.promote room.toSeedRoom room.mask src labels aux data.conjLeft.conjRight.conjLeft
  have block := join room.wide journal sites
  have start := loadRows room.toLoadRoom requestInit run back aux available₀ data items
    block (Entries.Variable.combined room.toSeedRoom journal)
  have boot := recover room.toLoadRoom f pol (Travel.pair log aux) available₀
  have same := Procedure.conjLeft (Procedure.conjLeft boot)
  have first := Procedure.conjRight (Procedure.conjRight (Procedure.conjRight same))
  have second := Procedure.conjRight (Procedure.conjRight (Procedure.conjRight first))
  have eq := Procedure.conjLeft (Procedure.conjRight (Procedure.conjRight (Procedure.conjRight second)))

  have pair := (members (Δ := Δ) room.memberBound (Exit.neg φ) φ _).impElim
    (.chainEq room.wide eq grade)
  exact join room.wide start.conjLeft (join room.wide start.conjRight.conjRight
    (join room.wide pair.conjLeft (join room.wide pair.conjRight.conjLeft
      (join room.wide pair.conjRight.conjRight
        (supply room.wide (request room.wide room.fields room.requestBound f run back p src labels log aux))))))

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
