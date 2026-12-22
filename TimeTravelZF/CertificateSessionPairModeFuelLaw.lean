import TimeTravelZF.CertificateSessionPairModeLaw
import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyCredit

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.PairMode
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Depth.Ledger
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses modeAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Arithmetic.Certificate.Parameter
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Mode (baseline)
open TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming legacy → oldRoute, choice → rowChoice, previous → oldPrevious, direct → oldDirect
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Waiting (modeSubst)
open TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming dispatch → dispatchLow
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
open Transfer.Dest Annotation Cert.Vault.Special
set_option pp.maxSteps 160
def rightFuel (rows : Proof Δ (FifthMode.rowsAt k (header g).budget table
      (Generate.decode v).log (Generate.decode v).board t))
    (deny : Proof Δ (FifthMode.denied t))
    (step : Proof Δ (.conj (secure k g s) (tripArrived k g v s t)))
    (paid : Proof Δ (Credit.funded (fst (papers t))))
    (tag : Proof Δ (modeAt 4 t))
    (hit : Proof Δ (result true k g s t)) :
    Proof Δ (nonzeroTerm (Frame.fuel (Generate.decode s).board)) := by
  let src := Generate.decode v
  have old := Proof.conjRight (Shelf.fromContext rows deny)
  have info := Proof.conjRight (Proof.conjRight (Proof.conjRight old))
  have held := Proof.conjLeft info
  have id := Proof.conjLeft (Selected.identifyPage (src := src) held (Proof.conjLeft (Proof.conjRight info)))
  have member := Proof.conjLeft (Proof.conjRight held)
  have live := Proof.impElim (Proof.impElim (Credit.read paid member) (.conjLeft tag)) (.conjLeft (.conjLeft hit))
  have board := Proof.conjLeft (Proof.conjRight (Proof.conjRight step))
  have ctl := Merge.controlEq (board.eqTrans (Merge.outputEq _ _ _ _))
  have eq := (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode id))).eqTrans
    ((Opening.Birth.pageFuel _ _).eqTrans (mapOne .leftCode ctl).symmEq)
  exact .impIntro (.impElim (PRA.under _ live) ((PRA.under _ eq).eqTrans assumeEq))

def fuelLaw (k : Nat) (σ : Fin 5 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let table := σ 3
  let t := σ 4
  let src := Generate.decode v
  Formula.imp (FifthMode.rowsAt k (header g).budget table src.log src.board t)
    (.imp (FifthMode.denied t)
    (.imp (.conj (secure k g s) (tripArrived k g v s t))
    (.imp (Credit.funded (fst (papers t)))
    (.imp (modeAt 4 t)
    (.imp (result true k g s t) (nonzeroTerm (Frame.fuel (Generate.decode s).board)))))))

def fuelProof (k : Nat) : Proof [] (fuelLaw k Term.var) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_)))))
  exact rightFuel (k := k) (g := .var 0) (v := .var 1) (s := .var 2) (table := .var 3) (t := .var 4)
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

theorem fuelSub (k : Nat) (σ : Fin 5 → Term n) :
    (fuelLaw k Term.var).subst σ = fuelLaw k σ := by
  have h := lawSub true k σ
  simp only [law,Formula.subst] at h
  have e := (Formula.imp.inj (Formula.imp.inj (Formula.imp.inj (Formula.imp.inj
    (Formula.imp.inj (Formula.imp.inj h).2).2).2).2).2).2
  simp only [fuelLaw,Formula.subst,Formula.neg,nonzeroTerm,modeSubst,(Formula.imp.inj e).1,(Formula.imp.inj e).2]
  (subst_formulas FifthMode.rowsAt FifthMode.denied Credit.funded)
  all_goals simp only [Generate.decode,History.header,Frame.fuel,controls,fst,snd,Term.subst_unary,Term.subst]
  all_goals rfl

def fuelAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Slot.formulaPeak (fuelLaw k Term.var) < S.arity)
    (σ : Fin 5 → Term n) : Procedure S Δ (fuelLaw k σ) := by
  rw [← fuelSub]
  exact .fixed σ (fuelProof k) bound
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.PairMode
