import TimeTravelZF.CertificateSessionMinimumSeedNumberHarvest

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Migration
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid TreeScan.Travel.Agreement
open TreeScan.Travel.Agreement.ProofTree TreeScan.Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open TimeTravelZF.Inaccessible.Deduction.Permanent
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open Ledger Lowering Track.Batch
open Replay Replay.SetReply Replay.SetReply.Ticket Replay.SetReply.Ticket.MobilePair
open Library.Partial (Walk.code)
open Cert.Vault.Correspondence (agreement)
open Path.Retain
open ProofTree.Context (owner equalEnv)
variable {n k : Nat} {Δ : List (Formula n)}
variable {N table p b s log bound w x c labels tape i y v f g a z : Term n}
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

open SetBirth.Loaded renaming valid → rowVerified
open SetBirth.Loaded.ArithmeticSeed renaming rows → rowSet, insert → addRow
variable {ctx xs cs : Term n}

open TreeScan.Library.Partial
open Inputs.Archive.Links.Cert.Vault
open TimeTravelZF.Inaccessible.Induction.Transfer (Literal.read)
variable {t r l h u o : Term n}


def base (k : Nat) (N table p b log labels tape y v f g x c : Term n) :=
  Formula.conj (.eq (Env.obj y) (Env.obj v)) (.conj (agreement y v f g)
    (rowVerified k N table p b log labels tape y f x c))

def bridge (k : Nat) (N table p b log labels tape y v f g x c a : Term n) :=
  Formula.imp (base k N table p b log labels tape y v f g x c)
    (rowVerified k N table p b log labels tape v g x a)

def migrate
    (link : Proof Δ (agreement w (Env.extended true w i) f g))
    (step : Proof Δ (bridge k N table p b log labels tape (owner c)
      (Env.extended true w i) f g x c a))
    (src : Proof Δ (.conj (equalEnv w (owner c))
      (rowVerified k N table p b log labels tape (owner c) f x c))) :
    Proof Δ (rowVerified k N table p b log labels tape w (tagTerm 11 g)
      (DynamicNumber.value x i)
      (TreeScan.node (Cert.header (tagTerm 11 g) (DynamicNumber.value x i) w .zero) a .zero)) := by
  have same := Proof.conjLeft src
  have obj := (Proof.conjLeft same).symmEq.eqTrans (Proof.conjLeft (Env.extendEq true w i)).symmEq
  have moved := (mapTwo (Walk.run true) (.refl f) (Proof.conjRight same).symmEq).eqTrans link
  exact wrap (.impElim step (.conjIntro obj (.conjIntro moved (.conjRight src))))

def extend
    (link : Proof Δ (agreement w (Env.extended true w i) f g))
    (step : Proof Δ (bridge k N table p b log labels tape (owner (Inputs.pick ctx cs f))
      (Env.extended true w i) f g (Inputs.pick ctx xs f) (Inputs.pick ctx cs f) a))
    (old : Proof Δ (rowSet k N table p b log labels tape w ctx xs cs))
    (hit : Proof Δ (Travel.mem ctx f)) :
    let val := DynamicNumber.value (Inputs.pick ctx xs f) i
    let cert := TreeScan.node (Cert.header (tagTerm 11 g) val w .zero) a .zero
    Proof Δ (rowSet k N table p b log labels tape w
      (TreeScan.push (tagTerm 11 g) ctx) (TreeScan.push val xs) (TreeScan.push cert cs)) :=
  addRow old (migrate link step (harvest old hit))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Migration
