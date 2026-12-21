
import TimeTravelZF.CertificateScreenFrame

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports formulaPeak)
open FamilyCode (ready grade moving physical pages checks)
open Inaccessible.Induction.Provenance
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k : Nat) (P : Ports)


open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Restart.Cutoff.Guarded
variable {m n j : Nat}
set_option maxHeartbeats 4000000
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (twin rebuilt)
open Template (HistoryRow Row)

def screenInitial (rest fallback : Program 3) (orig : Term 29) :=
  let s := baseState
  let vs := twin s.payload s.argument
  let cs := twin (rebuilt s.frame s.body s.payload s.receiverTree) s.argumentTree
  Dynamic.initial (z.cost k P) (z.screenAt k P) k rest fallback (z.scanAt k P)
    (.var 20) s.current (.var 27) s.log (.var 17) (.var 18) s.frame (.var 19) vs cs s.body orig

def screenRule (rest fallback : Program 3) (orig : Term 29) :
    Procedure (z.frame k P) [] (.imp (prepared k (z.cost k P)) (.imp (grade k)
      (.imp (sourceCargo k (z.cost k P) (z.scanAt k P))
      (.imp (oldSites (z.screenAt k P) (.var 10)) (.imp (dispatchAt k (z.cost k P))
        (z.screenInitial k P rest fallback orig)))))) := by
  let s := baseState
  let Q := z.bind k P
  have room := Q.returns k (frameWidth k) (frameController k)
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_))))
  exact Dynamic.start (f := z.cost k P) (site := z.screenAt k P) (scanner := z.scanAt k P)
    (p := .var 20) (src := s.current) (labels := .var 17) (tape := .var 18)
    (log := s.log) (shelf := .var 19) (tab := .var 27) (w₀ := s.frame) (φ := s.body)
    (vs := twin s.payload s.argument) (cs := twin (rebuilt s.frame s.body s.payload s.receiverTree) s.argumentTree)
    room rest fallback
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)) orig

def screenFromArchive (rest fallback : Program 3) (orig : Term 29)
    (room : ScreenRoom k (z.frame k P.guarded))
    (dispatch : z.screenConclusion k P.guarded (dispatchAt k (z.cost k P.guarded))) :
    z.screenConclusion k P.guarded (z.screenInitial k P.guarded rest fallback orig) := by
  let w := z.withJournal k P.guarded
  let L := Inaccessible.Induction.language k
  have r := (z.screenRule k P.guarded rest fallback orig).run (z.guardedFrame k P)
    (Template.Root.fields k width z.symbol) ((w.screenedJournal k P.guarded).opened k)
  have a := HistoryRow.apply (Row.history r L) (z.screenPrepared k P)
  have b := HistoryRow.apply a (Row.history (w.screenGrade k P.guarded) L)
  have c := HistoryRow.apply b (z.screenCargo k P)
  have d := HistoryRow.apply c (Row.history (w.screenSites k P.guarded room (z.guardedFrame k P)) L)
  exact HistoryRow.apply d dispatch

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
