import TimeTravelZF.CertificateSessionHistoryStartScan

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.StructuralStart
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
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Path.Retain Replay.SetReply.Ticket.MobilePair
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.LaunchScan (anyChild)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt
variable {pc x log labels tape w shelf ctx xs cs args vals certs f origin : Term n}

open Structural

def initial (k : Nat) (g v table x log labels tape w ctx xs cs : Term n) :=
  let r := Generate.decode v
  Formula.conj (geometryAt k v)
    (.conj (Env.live (width k r.board) (Env.obj w))
    (.conj (WidthScan.valid x (size (Env.obj w)))
      (ArithmeticSeed.rows k (History.header g).budget table r.log r.board log labels tape w ctx xs cs)))

def report (k : Nat) (g v table pc x log labels tape w shelf ctx xs cs args vals certs f : Term n) :=
  let r := Generate.decode v
  let origin := Decode.branch pc x w ctx xs cs log shelf
  Formula.conj (ArithmeticSeed.rows k (History.header g).budget table r.log r.board log labels tape w args vals certs)
    (.conj (Travel.mem args (Exit.neg f)) (.conj (Travel.mem args f)
      (.eq (.ternary Prepare.router g v (.unary Schedule.selectCode origin))
        (Synthesis.request args certs f log shelf origin))))

def bypass (g v : Term n)
    (cmd : Proof Δ (.eq (.unary Schedule.selectCode (Decode.branch pc x w ctx xs cs log shelf))
      (Synthesis.request args certs f log shelf origin))) :
    Proof Δ (.eq (.ternary Prepare.router g v
      (.unary Schedule.selectCode (Decode.branch pc x w ctx xs cs log shelf)))
      (Synthesis.request args certs f log shelf origin)) := by
  let z := selectedKey args certs f
  let Z := Formula.eq (Annotation.left (note z)) .zero
  let call := Control.callState args certs f log shelf
  refine TreeScan.Orient.split Z ?_ ?_
  · have zero : Proof (Z :: Δ) Z := assumeEq
    have eq := (mapThree .ifZero zero (.refl (waiting call origin)) (.refl call)).eqTrans (zeroBranch _ _)
    exact (mapThree Prepare.router (.refl _) (.refl _)
      ((PRA.under Z cmd).eqTrans eq)).eqTrans ((Prepare.untouched (j := 8) (by decide) _ _ _).eqTrans eq.symmEq)
  · have nz : Proof (Z.neg :: Δ) Z.neg := .logical (.premise .zero)
    have eq := (mapThree .ifZero (.impElim (zeroCases _) nz) (.refl (waiting call origin)) (.refl call)).eqTrans
      (succBranch _ _ _)
    exact (mapThree Prepare.router (.refl _) (.refl _)
      ((PRA.under Z.neg cmd).eqTrans eq)).eqTrans ((Prepare.untouched (j := 2) (by decide) _ _ _).eqTrans eq.symmEq)

def clashRead
    (old : Proof Δ (initial k g v table x log labels tape w ctx xs cs))
    (en : Proof Δ (TreeScan.enabled clashRule anyChild x ctx)) :
    Proof Δ (report k g v table pc x log labels tape w shelf ctx xs cs ctx xs cs (TreeScan.argument x)) := by
  have hit := Proof.conjRight (clashElim en)
  exact .conjIntro (.conjRight (.conjRight (.conjRight old)))
    (.conjIntro (Links.memberBridge (.conjRight hit)) (.conjIntro (Links.memberBridge (.conjLeft hit))
      (bypass g v (Schedule.clashCase pc w xs cs log shelf en))))

def splitFacts (k : Nat) (g v table pc x log labels tape w shelf ctx xs cs : Term n) :=
  let l := fst (TreeScan.argument x)
  let r := snd (TreeScan.argument x)
  report k g v table pc x log labels tape w shelf ctx xs cs
    (Join.context ctx l r) (Join.values ctx xs l r) (Join.trees w ctx xs cs l r) (targetJoin l r)

def splitRead
    (old : Proof Δ (initial k g v table x log labels tape w ctx xs cs))
    (en : Proof Δ (TreeScan.enabled splitRule anyChild x ctx)) :
    Proof Δ (splitFacts k g v table pc x log labels tape w shelf ctx xs cs) := by
  have data := Proof.conjRight old
  have support := Proof.conjRight (Proof.conjRight data)
  have rows := Proof.conjLeft support
  have chk := Proof.conjLeft (Proof.conjRight support)
  have deep := Proof.conjLeft (Proof.conjRight (Proof.conjRight support))
  have checked := Proof.conjRight (Proof.conjRight (Proof.conjRight support))
  have result := Proof.impElim (Proof.impElim (Synthesis.splitProof _ table _ _ log (size log) w ctx xs cs labels x)
    (.conjIntro rows (.conjIntro chk deep))) en
  have hits := Proof.conjRight (terminalElim en)
  have ready := Proof.conjLeft result
  have more := Proof.conjRight ready
  have mem := Proof.conjRight result
  exact .conjIntro (.conjIntro (.conjLeft ready) (.conjIntro (.conjLeft more) (.conjIntro (.conjRight more)
    (Invoke.join rows checked (Links.memberBridge (.conjLeft hits)) (Links.memberBridge (.conjLeft (.conjRight hits)))))))
    (.conjIntro (.conjLeft mem) (.conjIntro (.conjRight mem) (bypass g v (Join.command pc w xs cs log shelf en))))

def instFacts (k : Nat) (g v table pc x log labels tape w shelf ctx xs cs : Term n) :=
  report k g v table pc x log labels tape w shelf ctx xs cs
    (Thin.Instance.context ctx (fst (TreeScan.argument x)))
    (TreeScan.push (Thin.Instance.value w ctx xs (Exit.premise (lhs x)) (snd (TreeScan.argument x))) xs)
    (Thin.Instance.trees x w ctx xs cs) (tagTerm 10 (fst (TreeScan.argument x)))

def instRead
    (old : Proof Δ (initial k g v table x log labels tape w ctx xs cs))
    (en : Proof Δ (TreeScan.enabled TreeScan.Inst.rule anyChild x ctx)) :
    Proof Δ (instFacts k g v table pc x log labels tape w shelf ctx xs cs) := by
  have data := Proof.conjRight old
  have support := Proof.conjRight (Proof.conjRight data)
  have rows := Proof.conjLeft support
  have chk := Proof.conjLeft (Proof.conjRight support)
  have deep := Proof.conjLeft (Proof.conjRight (Proof.conjRight support))
  have checked := Proof.conjRight (Proof.conjRight (Proof.conjRight support))
  have diag := Proof.conjLeft (Proof.conjRight (Proof.conjLeft old))
  have info := Scan.instFacts en
  have slots := WidthScan.instanceAtPart (WidthScan.change (Proof.conjLeft info) (.refl _) (Proof.conjLeft (Proof.conjRight data)))
  have inside := replaceBound (.refl _) (mapOne .succ (pairFields.right _ _)) slots
  have prem := Proof.conjRight (Proof.conjRight info)
  have hit := Proof.conjLeft prem
  have eq := Proof.conjRight prem
  have pos := Thin.Instance.pack rows (Proof.conjLeft data) diag inside hit eq
  have ok := Synthesis.atObject (.conjIntro rows (.conjIntro chk deep)) inside hit eq
  refine .conjIntro (.conjIntro (Shelf.insert rows pos)
    (.conjIntro (.conjIntro
      (Ledger.Physical.add (.conjLeft chk) (.conjLeft (.conjLeft ok)))
      (TreeCheck.add (.conjRight chk) (.conjRight (.conjLeft ok))))
      (.conjIntro (Deep.add deep (.conjRight ok)) ?_)))
    (.conjIntro (memTail _ (.conjLeft (.conjRight info))) (.conjIntro (memHead _ _)
      (bypass g v (Scan.command pc w xs cs log shelf en))))
  have self := Depth.Color.Checked.read diag
    (Prefix.Check.live _ (Env.objectBound (Proof.conjLeft data) (snd (TreeScan.argument x))))
  have guards := Proof.conjRight checked
  refine Vault.includeHead checked (Invoke.restoreMobile rows (.conjLeft checked) inside hit eq)
    (TagReturn.packObject (k := Left.ReserveCheck.packetGuard) .zero .zero self
      (TagBinding.restoreValid (k := Left.ReserveCheck.packetGuard) inside eq
        (Invoke.align Left.ReserveCheck.packetGuard (.conjLeft guards) hit)))
    (TagReturn.packObject (k := Check.packetGuard k) .zero .zero self
      (TagBinding.restoreValid (k := Check.packetGuard k) inside eq
        (Invoke.align (Check.packetGuard k) (.conjRight guards) hit)))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.StructuralStart
