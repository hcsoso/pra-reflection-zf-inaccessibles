import TimeTravelZF.CertificateSessionRegularLoad

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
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

open Service.Least (formulas replies certificates)


def dataAt (k : Nat) (A : Aux.F) (g v table t : Term n) :=
  let N := (header g).budget
  let dst := Generate.decode v
  let z := keyAt t
  let x := valueAt k N (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))
  let c := Shelf.returnedTree k N (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))
  let w := Minimum.Reply.base (Annotation.frame (note z))
  let trees := certificates A (note z) x c (savedXs z) (savedTrees (snd (snd (localData t))) z)
  ArithmeticSeed.rows k N table dst.log dst.board (fst (papers t)) (snd (papers t)) (fst (localData t))
    w (Service.Least.formulas A) (Service.Least.replies x (savedXs z)) trees

def rebuild (A : Aux.F) (items : Proof Δ (itemOutput k g v table t))
    (gate : Proof Δ (Service.Least.Search.bodyMatches A
      (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t)))))) :
    Proof Δ (dataAt k A g v table t) := by
  let N := (header g).budget
  let dst := Generate.decode v
  let log := fst (papers t)
  let labels := snd (papers t)
  let tape := fst (localData t)
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let F := fst (snd (snd (clauses t)))
  let z := keyAt t
  let shelf := snd (snd (localData t))
  let c := Shelf.returnedTree k N args certs F
  let x := valueAt k N args certs F
  let w := Shelf.target args certs F
  have own := ChallengeRead.ownerAt (Δ := Δ) .zero w (Shelf.source z) x
    (Shelf.liveTree k N args certs F) .zero (Shelf.liveOwner k args certs F) F
  have cert := ChallengeRead.headCertified items own
  have tree := Proof.conjLeft cert
  have guards := Proof.conjRight cert
  have lt := ArithmeticReturn.smaller A gate tree (Proof.conjRight guards)
  have rest := Minimum.Reply.restRows (Proof.conjLeft items)
  have resolved := Service.Least.accept A .zero gate tree guards rest
  have ready := Service.Least.clashRows (.conjRight (.conjRight resolved)) (.conjLeft (.conjRight resolved))
  have checked := Proof.conjRight (Proof.conjRight (Proof.conjRight items))
  have rows := Proof.conjLeft checked
  have tail : Proof Δ (Vault.checked k labels tape (snapshot k dst.log dst.board)
      w (savedCtx z) (savedXs z) (savedTrees shelf z)) :=
    .conjIntro (Minimum.Reply.restRows rows)
      (.conjIntro (Minimum.Reply.restRows (.conjLeft (.conjRight checked)))
        (Minimum.Reply.restRows (.conjRight (.conjRight checked))))
  have first := Proof.conjLeft (Parametric.Checked.take (Minimum.Reply.front (Proof.conjLeft (Proof.conjRight checked))))
  have second := Proof.conjLeft (Parametric.Checked.take (Minimum.Reply.front (Proof.conjRight (Proof.conjRight checked))))
  have head : Proof Δ (Vault.Lower.safeTree k labels tape (snapshot k dst.log dst.board) w (Shelf.source z) x c) :=
    .conjIntro ((Vault.testEq _ _ _ _ _ _ _).symmEq.eqTrans (Minimum.Reply.front rows))
      (.conjIntro (Parametric.relabel own (.refl _) (.refl _) first)
        (Parametric.relabel own (.refl _) (.refl _) second))
  have vault := Vault.Lower.assemble (t := note z) A gate lt tree head tail
  exact .conjIntro (.conjLeft ready) (.conjIntro (.conjLeft (.conjRight ready))
    (.conjIntro (.conjRight (.conjRight ready)) vault))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
