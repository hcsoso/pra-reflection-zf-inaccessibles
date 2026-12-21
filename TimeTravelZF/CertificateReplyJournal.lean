import TimeTravelZF.CertificateReplyCargo
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Travel TreeScan.Travel.Grid TreeScan.Travel.Agreement
open ProofTree ProofTree.Depth Ledger Inputs Inputs.Archive Inputs.Archive.Links
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Travel (snoc)
open TimeTravelZF.Inaccessible.Induction.Transfer
variable {n k : Nat} {Δ : List (Formula n)}
variable {N table p b log labels tape y f x c ctx xs cs z u l a d shelf : Term n}

open TimeTravelZF.Inaccessible.Induction (NumericBridge.Position)
open TimeTravelZF.Inaccessible.Induction.NumericBridge (Tower.price)
open Travel.Funding (required)
open ObjectWalk (DiagonalRead.accepts)
variable {T : Signed.Formula} {ts : List (Term n)}

open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded renaming anchors → seedPair
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming rootFor → rootData, combined → priorGate
open Reindex (emptyFrame compiledTable)

open TimeTravelZF.Inaccessible.Induction.Provenance (intact importRows)
open Arithmetic.Stopping
variable {m : Nat}

open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Journal renaming filed → registered, add → addRecord, nil → noRecords
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming file → fileRecord
variable {scanner : Program 3}

open TimeTravelZF.Inaccessible.Induction.NumericBridge
open TimeTravelZF.Inaccessible.Induction.Provenance (siteAt)
open Travel (slot)
open Cert.Vault.Special
open Target (savedPage)
variable {J : Formula n} {P B : Term n}


open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic (cargoAt)


namespace NumericalReply
open Tower (Site PairData)
open Tower.Runtime
open TimeTravelZF.Inaccessible.Induction
open Service.Least
open Cert.Vault.Special.Support.Check (which)
variable {G : Site n} {D : PairData n} {j w t g h s v : Term n}
set_option maxHeartbeats 450000

open Arithmetic.Certificate.Symbolic (journal inspector)
open Provenance.Restart.Cutoff.Guarded.Entries.Variable (schema free instantiate)
open SourceLog (args fields)
open Annotation (consEq)
variable {fuel : Program 1}
def journalEq (fuel : Program 1) (scanner : Program 3) (p t r : Term n) :
    Proof Δ (.eq (.binary (inspector fuel scanner) (Links.target t r) p)
      (.app (Test.code (Provenance.Restart.Cutoff.Guarded.Entries.Variable.schema fuel scanner)) (args p (Annotation.origin t) (sourceF r)
        (Annotation.left t) (Annotation.frame t) (Links.context r)))) := by
  let σ := Path.binaryArgs (Links.target t r) p
  have input : Proof Δ (.eq (.app (.proj 0) σ) (Links.target t r)) := .equation (.proj 0 σ)
  have rest := Path.Copy.R input
  have row := Path.Copy.R rest
  have site := Path.Copy.L row
  have body := Path.Copy.R (Path.Copy.R (Path.Copy.R site))
  have ent := Path.Copy.L (Path.Copy.R row)
  refine Proof.replaceArgs (xs := argumentTerms σ fields) (.equation (.comp _ fields σ)) ?_
  exact consEq (.equation (.proj 1 σ)) (consEq (Path.Copy.L site)
    (consEq (Path.Copy.L rest) (consEq (Path.Copy.L body) (consEq (Path.Copy.R body)
    (consEq (Path.Copy.L (Path.Copy.R ent)) (fun j => Fin.elim0 j))))))

def zeroSource (G : Site n) (D : PairData n) (w j : Term n) :
    Proof Δ (.eq (Annotation.left (issuedNote G D w j)) .zero) := by
  have pivot := Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) (issuedNote G D w j)))))))
  exact Annotation.head (Annotation.tail (Annotation.tail pivot))

def write (G : Site n) (D : PairData n) (w f j : Term n)
    (old : Proof Δ (journal fuel scanner a log)) :
    Proof Δ (journal fuel scanner a (pushRow G D log w f j)) := by
  let t := issuedNote G D w j
  let r := reference log f .zero .zero .zero
  refine Entries.append old ((journalEq fuel scanner a t r).eqTrans
    ((Test.correct _ (Provenance.Restart.Cutoff.Guarded.Entries.Variable.free fuel scanner)).give ?_))
  rw [Provenance.Restart.Cutoff.Guarded.Entries.Variable.instantiate]
  exact .impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ (zeroSource G D w j))))

def cargo (w f j : Term n) (data : Proof Δ (D.ready G))
    (old : Proof Δ (cargoAt fuel scanner a G.level G.budget G.table G.pages G.board
      labels tape log shelf)) :
    Proof Δ (cargoAt fuel scanner a G.level G.budget G.table G.pages G.board
      labels tape (pushRow G D log w f j) (snoc shelf .zero)) :=
  appendCargo (log := log) (shelf := shelf) (labels := labels) (tape := tape)
    (K := journal fuel scanner a (pushRow G D log w f j)) (J := journal fuel scanner a log) w f j data old
    (write (fuel := fuel) (scanner := scanner) (a := a) G D w f j old.conjLeft.conjRight.conjLeft)

end NumericalReply
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed