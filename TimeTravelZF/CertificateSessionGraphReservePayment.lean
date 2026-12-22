import TimeTravelZF.CertificateSessionCallbackRecord
import TimeTravelZF.CertificateSessionPermitChallenge

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Annotation (counter)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses)
open TreeScan.ClosedUse (form)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Path.Retain
variable {n k : Nat} {Δ : List (Formula n)} {g s w t table log args vals certs f : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 320

namespace GraphPayment
open Ledger.Facts (pt)
open ProofTree.Context (branchEnv)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (unpackEdge)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic

def report (k : Nat) (_g s z : Term n) :=
  let dst := Generate.decode s
  Formula.imp (.eq (Service.mode (note z)) (.numeral 8))
    (.conj (.eq (Command.pointer dst.board) .zero)
      (Env.live (width k dst.board) (Env.obj (ProofTree.Context.resume (note z)))))

def read {src : Row n}
    (old : Proof Δ (Shelf.valid k (header g).budget table src.log src.board log
      (size log) w args vals certs))
    (audit : Proof Δ (PageTest.holds (Collect.program k) (header g).budget src.log log))
    (deny : Proof Δ (mem args (Exit.neg f)))
    (step : Proof Δ (Selected.physicalReturn k g (selectedKey args certs f) src (Generate.decode s)))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero)) :
    Proof Δ (report k g s (selectedKey args certs f)) := by
  have saved := PageTest.selected (src := src) audit old deny
  refine .impIntro ?_
  let z := selectedKey args certs f
  let M := Formula.eq (Service.mode (note z)) (.numeral 8)
  have mode := branchAssumption (Δ := Δ) (.eq (Service.mode (note z)) (.numeral 8))
  have info := Proof.impElim (useSaved (PRA.under M saved)) (PRA.under M zero)
  have paid := Proof.impElim (Proof.conjLeft (Proof.conjRight info)) mode
  have previous := Proof.conjRight paid
  have raw := Proof.conjRight (Shelf.fromContext old deny)
  have pin := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight raw))))
  have free := Service.Regular.clear (PRA.under M pin) (.impIntro (.impElim (Anchor.distinct 8 1 (by decide))
    ((PRA.under _ mode.symmEq).eqTrans assumeEq)))
  have board := Proof.conjLeft (Proof.conjRight (Proof.conjRight step))
  have ctl := Merge.controlEq (board.eqTrans (Merge.outputEq _ _ _ _))
  have ptr := (PRA.under M (mapOne .rightCode ctl)).eqTrans free
  let q := Shelf.trip (header g).budget z
  have obj := Proof.conjLeft (branchEnv (Δ := Δ) (counter (note z)) (Annotation.frame (note z)))
  have more := Merge.leftBound src.board q previous
  have live := replaceBound (PRA.under M ((postWidth k _ _ _).eqTrans (mapOne (Machine.width k) board).symmEq))
    (PRA.under M (mapOne .succ (Env.peakMap obj).symmEq)) more
  exact .conjIntro ptr live

def law (k : Nat) (σ : Fin 5 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let table := σ 3
  let t := σ 4
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let F := fst (snd (snd (clauses t)))
  let old := itemRows k g v table t (fst (snd (localData t))) args (snd (fst (clauses t))) certs
  Formula.imp (takeR old) (.imp (PageTest.holds (Collect.program k) (header g).budget (Generate.decode v).log (fst (papers t))) (.imp (Travel.mem args (Exit.neg F))
    (.imp (.conj (secure k g s) (tripArrived k g v s t))
      (.imp (.eq (Annotation.left (note (keyAt t))) .zero) (report k g s (keyAt t))))))

def proof (k : Nat) : Proof [] (law k Term.var) := by
  let t : Term 5 := .var 4
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_))))
  exact read (k := k) (g := .var 0) (table := .var 3)
    (src := Generate.decode (.var 1)) (s := .var 2)
    (log := fst (papers t))
    (w := fst (snd (localData t))) (args := fst (fst (clauses t)))
    (vals := snd (fst (clauses t))) (certs := fst (snd (clauses t))) (f := fst (snd (snd (clauses t))))
    (.conjLeft (.logical (.premise (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

theorem lawSub (k : Nat) (σ : Fin 5 → Term n) :
    (law k Term.var).subst σ = law k σ := by
  simp only [law,Formula.subst,subR,subItems,secureSub,
    numberSubst,Term.subst,Travel.mem,Exit.neg,TreeScan.push,Generate.decode,
    clauses,localData,fst,snd,Term.subst_binary,Term.subst_unary]
  have h := Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing.lawSub k σ
  simp only [Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing.law,Formula.subst] at h
  have e := (Formula.imp.inj (Formula.conj.inj (Formula.imp.inj h).2).2).2
  rw [e]
  (subst_formulas PageTest.holds report keyAt papers Annotation.left)
  all_goals simp only [Generate.decode,History.header,fst,snd,
    Term.subst_unary,Term.subst]
  all_goals rfl

end GraphPayment

namespace GraphWitness

def result (k : Nat) (g s t : Term n) :=
  let N := (History.header g).budget
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let F := fst (snd (snd (clauses t)))
  let dst := Generate.decode s
  let x := lhs (valueAt k N args certs F)
  let w := ProofTree.Context.resume (note (keyAt t))
  Env.live (width k dst.board) (Env.obj (Env.extended false w x))

def law (k : Nat) (σ : Fin 4 → Term n) :=
  let t := σ 3
  let z := keyAt t
  let dst := Generate.decode (σ 1)
  Formula.imp (itemOutput k (σ 0) (σ 1) (σ 2) t)
    (.imp (.eq (sourceF (refAt (fst z))) (form Callback.graph.source))
      (.imp (Env.live (width k dst.board) (Env.obj (ProofTree.Context.resume (note z))))
        (result k (σ 0) (σ 1) t)))

def proof (k : Nat) : Proof [] (law k Term.var) := by
  let t : Term 4 := .var 3
  let g : Term 4 := .var 0
  let dst := Generate.decode (.var (n := 4) 1)
  let z := keyAt t
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let F := fst (snd (snd (clauses t)))
  let N := (History.header g).budget
  refine .impIntro (.impIntro (.impIntro ?_))
  refine pushLive _ _ (.logical (.premise .zero)) ?_
  refine replaceBound (Prefix.Check.countEq (Supply.archive k dst.log) k dst.board) (.refl _) ?_
  refine Proof.conjLeft (Proof.conjLeft (SetReply.witness (SetReply.relabel
    ((show Proof _ (.eq (sourceF (refAt (fst z))) (form Callback.graph.source)) from
      .logical (.premise (.succ .zero))).eqTrans Higher.graphShape)
    (ChallengeRead.headCertified (k := k) (N := N) (table := .var 2) (p := dst.log) (b := dst.board)
      (log := fst (papers t)) (labels := snd (papers t)) (tape := fst (localData t))
      (w := Shelf.target args certs F) (f := Shelf.source z) (ctx := savedCtx z)
      (x := valueAt k N args certs F) (xs := savedXs z)
      (c := Shelf.returnedTree k N args certs F) (cs := savedTrees (snd (snd (localData t))) z)
      (.logical (.premise (.succ (.succ .zero))))
      (ChallengeRead.ownerAt .zero (Shelf.target args certs F) (Shelf.source z) (valueAt k N args certs F)
        (Shelf.liveTree k N args certs F) .zero (Shelf.liveOwner k args certs F) F)))))

theorem lawSub (k : Nat) (σ : Fin 4 → Term n) :
    (law k Term.var).subst σ = law k σ := by
  simp only [law,Formula.subst,outputSub,Term.subst]
  (subst_formulas result Env.live keyAt refAt sourceF note ProofTree.Context.resume form)
  all_goals simp only [Generate.decode,History.header,fst,snd,Term.subst_unary,Term.subst]
  all_goals rfl

end GraphWitness

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry
