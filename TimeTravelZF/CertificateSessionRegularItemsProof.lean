import TimeTravelZF.CertificateSessionRegularLoad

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


open Launch.BankSeed.Numerals.Batch
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall (reference)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy (padLabels)
open Service.Regular.Refill (pairTrees)
open Seal.Regular (depsCtx stash)
variable {u : Term n}

def rowData (k : Nat) (g s u table t : Term n) (after : Bool) :=
  let N := (header g).budget
  let src := Generate.decode s
  let dst := Generate.decode u
  let z := keyAt t
  let a := Seal.Regular.Gate.firstRep (Annotation.frame (note z))
  let y := candidate k g (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))
  let d := Env.get (savedXs z) .zero
  let c := Env.get (savedTrees (snd (snd (localData t))) z) .zero
  let m := Service.Regular.Refill.payload k g (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))
  let w := Seal.Regular.frame a y
  let xs := stash d m
  let cs := pairTrees a y d c m
  let log := fst (papers t)
  let L := padLabels (snd (papers t)) 2
  let H := padLabels (fst (localData t)) 2
  let next := Cutting.extended k N .zero Seal.Regular.question .zero log w xs depsCtx src
  let tree := Cutting.cert k N .zero Seal.Regular.question .zero log w xs depsCtx src
  let x := Cutting.value k N .zero .zero w xs src
  if after then
    ArithmeticSeed.rows k N table dst.log dst.board next L H w (TreeScan.push Seal.Regular.goal depsCtx)
      (TreeScan.push (Service.Regular.Refill.argument y m x) xs)
      (TreeScan.push (Service.Regular.Refill.witness w y m x tree) cs)
  else ArithmeticSeed.rows k N table dst.log dst.board log L H w depsCtx xs cs

def installRows
    (items : Proof Δ (itemOutput k g v table t))
    (matched : Proof Δ (result k g v t))
    (reset : Proof Δ (refreshed k g v s table t))
    (budget : Proof Δ (Internal.lower (header g).budget (.unary .succ .one)))
    (step : Proof Δ (IndexedPair.result k g s u .zero))
    (old : Proof Δ (rowData k g s u table t false)) :
    Proof Δ (rowData k g s u table t true) := by
  let src := Generate.decode v
  let mid := Generate.decode s
  let dst := Generate.decode u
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
  let a := Seal.Regular.Gate.firstRep (Annotation.frame (note z))
  let d := Env.get (savedXs z) .zero
  let c := Env.get (savedTrees shelf z) .zero
  let m := Service.Regular.Refill.payload k g args certs F
  let b := debit mid.board
  let first := Series.body k N mid.log b .zero 1
  let p := Series.logAt k N mid.log b .zero 1
  let w := Seal.Regular.frame a y
  let xs := stash d m
  let memo := Cutting.memo k N .zero .zero w xs mid
  let ref := reference log Seal.Regular.question depsCtx .zero .zero
  have board := Proof.conjLeft (Proof.conjRight step)
  have diag := afterDiagonal (k := k) (N := N) (p := p) (b := first) (c := .one) (i := .zero) (f := .one)
    (e := .binary (Machine.upperEdges k) first .zero) (Launch.BankSeed.Numerals.Batch.Supply.archive k dst.log) board
  have renew := Proof.conjLeft (Proof.conjRight (Proof.conjRight reset))
  have gate := Service.Regular.Refill.admit (src := mid) log a d m (.conjLeft renew)
  have call := Service.Regular.Refill.callable (src := mid) (dst := dst) table log d m
    (.conjLeft (.conjRight renew)) gate budget (.conjLeft step) board
  have chk := Proof.conjLeft (Proof.conjRight old)
  have ready := Service.Regular.Refill.closePair (p := dst.log) (b := dst.board)
    (x := Cutting.value k N .zero .zero w xs mid)
    (z := Cutting.cert k N .zero Seal.Regular.question .zero log w xs depsCtx mid) (a := a) (y := y) (d := d) (m := m) (c := c) (log := log)
    (labels := padLabels labels 2) (table := table) (N := N) (Links.target memo ref)
    (.conjIntro (.conjLeft old) (.conjIntro chk (.conjLeft (.conjRight (.conjRight old))))) diag call
  have mem := Service.Regular.Refill.extract (a := a) (y := y) (c := c) (d := d) (m := m) chk
  have self := Color.Checked.read diag (Proof.conjLeft (Proof.conjLeft mem))
  have lit := Vault.Refill.atSecond (a := a) (y := y) (c := c) (d := d) (m := m)
    (Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight old))))
  let x := Cutting.value k N .zero .zero w xs mid
  have checked := Vault.Refill.combined (d := d) x neg lit self (Vault.Refill.ticket gate)
  exact .conjIntro (.conjLeft ready) (.conjIntro (.conjLeft (.conjRight ready))
    (.conjIntro (.conjRight (.conjRight ready)) checked))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.RegularMatch