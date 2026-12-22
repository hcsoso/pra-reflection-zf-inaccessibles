import TimeTravelZF.CertificateSessionMinimumRowsLaw
import TimeTravelZF.CertificateSessionMinimumMajorantGate
import TimeTravelZF.CertificateSessionMinimumMajorantPaid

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


open Arithmetic.Certificate.Majorant
open Arithmetic.Certificate.MinimumRebuildCode (Produces)

def prepared (k : Nat) (g v table t : Term n) :=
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
  let s := snapshot k dst.log dst.board
  let ctx := savedCtx z
  let xs := savedXs z
  let cs := savedTrees shelf z
  Formula.conj (SetReply.certified k N table dst.log dst.board log labels w (Shelf.source z) x c)
    (.conj (Shelf.valid k N table dst.log dst.board log (size log) w ctx xs cs)
      (.conj (Vault.Lower.safeTree k labels tape s w (Shelf.source z) x c)
        (Vault.checked k labels tape s w ctx xs cs)))

def prepare (items : Proof Δ (itemOutput k g v table t)) :
    Proof Δ (prepared k g v table t) := by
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
  have rest := Minimum.Reply.restRows (Proof.conjLeft items)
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
  exact .conjIntro cert (.conjIntro rest (.conjIntro head tail))

def premise (q ctx t : Term n) :=
  let z := keyAt t
  let w := Annotation.frame (note z)
  let ns := Env.nums w
  Formula.conj (.eq (Shelf.source z) q) (.conj (.eq (fst w) (.numeral 2))
    (.conj (.eq ns (TreeScan.push (hd ns) (tl ns))) (.eq (savedCtx z) ctx)))

def proposed (k : Nat) (g v table t fs trees : Term n) :=
  let N := (header g).budget
  let dst := Generate.decode v
  let z := keyAt t
  let x := valueAt k N (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))
  let w := Minimum.Reply.base (Annotation.frame (note z))
  ArithmeticSeed.rows k N table dst.log dst.board (fst (papers t)) (snd (papers t)) (fst (localData t))
    w fs (Service.Least.replies x (savedXs z)) trees

def regularPart (k : Nat) (g v table t fs trees : Term n) :=
  let X := proposed k g v table t fs trees
  Formula.conj (Arithmetic.Certificate.FamilyCode.left X)
    (.conj (Arithmetic.Certificate.FamilyCode.left (takeR X))
      (Arithmetic.Certificate.FamilyCode.left (takeR (takeR X))))

def vaultPart (k : Nat) (g v table t fs trees : Term n) :=
  takeR (takeR (takeR (proposed k g v table t fs trees)))

def assembleLaw (k : Nat) (g v table t q ctx fs trees : Term n) :=
  let H := Formula.conj (prepared k g v table t) (premise q ctx t)
  Formula.imp (.imp H (regularPart k g v table t fs trees))
    (.imp (.imp H (vaultPart k g v table t fs trees))
      (.imp (itemOutput k g v table t) (.imp (premise q ctx t) (proposed k g v table t fs trees))))

def assembleProof (k : Nat) (g v table t q ctx fs trees : Term n) :
    Proof [] (assembleLaw k g v table t q ctx fs trees) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro ?_)))
  have h := prepare (k := k) (g := g) (v := v) (table := table) (t := t)
    (Δ := [premise q ctx t, itemOutput k g v table t,
      .imp (.conj (prepared k g v table t) (premise q ctx t)) (vaultPart k g v table t fs trees),
      .imp (.conj (prepared k g v table t) (premise q ctx t)) (regularPart k g v table t fs trees)])
    (.logical (.premise (.succ .zero)))
  have both := Proof.conjIntro h (B := premise q ctx t) (.logical (.premise .zero))
  have ready := Proof.impElim (B := regularPart k g v table t fs trees)
    (.logical (.premise (.succ (.succ (.succ .zero))))) both
  have vault := Proof.impElim (B := vaultPart k g v table t fs trees)
    (.logical (.premise (.succ (.succ .zero)))) both
  exact .conjIntro (.conjLeft ready) (.conjIntro (.conjLeft (.conjRight ready))
    (.conjIntro (.conjRight (.conjRight ready)) vault))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
