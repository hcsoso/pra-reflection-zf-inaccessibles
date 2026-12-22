import TimeTravelZF.CertificateSessionRegularReset
import TimeTravelZF.CertificatePolicyPositive

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.RegularMatch
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses modeAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Arithmetic.Certificate.Parameter
open Depth.Ledger
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (syncSaved)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Service.Regular
open Annotation (counter)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

def vault (k : Nat) (g s t : Term n) :=
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let F := fst (snd (snd (clauses t)))
  let z := selectedKey args certs F
  let X := Seal.Regular.Gate.firstRep (Annotation.frame (note z))
  let y := candidate k g args certs F
  let m := Service.Regular.Refill.payload k g args certs F
  let d := Env.get (savedXs z) .zero
  let c := Env.get (savedTrees (snd (snd (localData t))) z) .zero
  let dst := Generate.decode s
  Vault.checked k (snd (papers t)) (fst (localData t)) (snapshot k dst.log dst.board)
    (Seal.Regular.frame X y) Seal.Regular.depsCtx (Seal.Regular.stash d m)
    (Service.Regular.Refill.pairTrees X y d c m)

/-- The returned rows already carry all three vault checks. Separate
    the saved denial from the overlap at their head before changing the pin. -/
def vaultRead
    (items : Proof Δ (itemOutput k g v table t))
    (matched : Proof Δ (result k g v t))
    (step : Proof Δ (IndexedReset.result k g v s
      (candidate k g (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t)))))))
    (state : Proof Δ (secure k g v)) (live : Proof Δ (Positive.presentLog v))
    (len : Proof Δ (.eq (size (snd (papers t))) (size (Generate.decode v).log))) :
    Proof Δ (vault k g s t) := by
  let src := Generate.decode v
  let dst := Generate.decode s
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let F := fst (snd (snd (clauses t)))
  let z := keyAt t
  let y := candidate k g args certs F
  let N := (header g).budget
  let log := fst (papers t)
  let labels := snd (papers t)
  let tape := fst (localData t)
  let shelf := snd (snd (localData t))
  have checked := Proof.conjRight (Proof.conjRight (Proof.conjRight items))
  have rows := Proof.conjLeft checked
  have tail : Proof Δ (Vault.checked k labels tape (snapshot k src.log src.board)
      (Shelf.target args certs F) (savedCtx z) (savedXs z) (savedTrees shelf z)) :=
    .conjIntro (Minimum.Reply.restRows rows)
      (.conjIntro (Minimum.Reply.restRows (.conjLeft (.conjRight checked)))
        (Minimum.Reply.restRows (.conjRight (.conjRight checked))))
  have reg := Proof.conjLeft matched
  have neg := Vault.Refill.point (z := z) (shelf := shelf) reg tail
  have head := (Vault.testEq _ _ _ _ _ _ _).symmEq.eqTrans (Minimum.Reply.front rows)
  have tree := Proof.conjLeft (Parametric.Checked.take (Minimum.Reply.front (Proof.conjLeft items)))
  have own := ChallengeRead.ownerAt (Δ := Δ) .zero (Shelf.target args certs F) (Shelf.source z)
    (valueAt k N args certs F) (Shelf.liveTree k N args certs F) .zero (Shelf.liveOwner k args certs F) F
  have eq := (Proof.conjLeft reg).eqTrans Seal.Regular.questionEq
  have reps := Proof.conjLeft (Env.unpack (Proof.conjLeft (Proof.conjRight reg)))
  have frame := (Proof.conjLeft (ProofTree.Context.branchEnv (Δ := Δ)
    (counter (note z)) (Annotation.frame (note z)))).eqTrans reps
  have lit := Vault.Refill.extract (Parametric.relabel own eq (.refl _) tree) head frame
  have mem := Proof.conjLeft (Proof.conjLeft (Proof.conjRight matched))
  have pos := Proof.conjLeft (Proof.conjRight (Proof.conjLeft mem))
  have sync := syncSaved len live (Proof.conjLeft (Proof.conjRight state))
  have next := Vault.Refill.keep (s := snapshot k src.log src.board)
    (t := snapshot k src.log (Frame.refilled N src.board y)) (L := labels) (H := tape)
    (fun h => Service.Regular.Refill.keepDot N y h) (Service.Regular.Refill.directed k N src.log src.board y)
    (fun h => h) (fun h => h) (withinSelf _) sync pos lit
  have view := Paste.viewEq k (Proof.conjLeft step) (Proof.conjLeft (Proof.conjRight step))
  exact Vault.Scan.retag view (.refl _) (.refl _) (.refl _) (.refl _)
    (Vault.Refill.prepareRows (Env.get (savedXs z) .zero) neg next)

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.RegularMatch
