import TimeTravelZF.BoundaryTISeedIssue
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

def rows (k : Nat) (N table p b log labels tape y ctx xs cs : Term n) :=
  let s := snapshot k p b
  Formula.conj (Shelf.valid k N table p b log (size log) y ctx xs cs)
    (.conj (Tail.checks labels s ctx xs cs)
    (.conj (Deep.aligned ctx xs cs) (Vault.checked k labels tape s y ctx xs cs)))

def empty (k : Nat) (N table p b log labels tape y : Term n) :
    Proof Δ (rows k N table p b log labels tape y .zero .zero .zero) :=
  .conjIntro (Shelf.empty _ _ _ _ _ _ _ _)
    (.conjIntro (.conjIntro (Ledger.Physical.empty _) (TreeCheck.empty _ _))
      (.conjIntro (.conjRight ArithmeticReturn.seed)
        (.conjIntro (Inputs.initial _ _)
          (.conjIntro (Left.ReserveCheck.empty _ _) (Check.empty _ _ _)))))

def extend (z : Term n) (old : Proof Δ (rows k N table p b log labels tape y ctx xs cs)) :
    Proof Δ (rows k N table p b (snoc log z) labels tape y ctx xs cs) :=
  .conjIntro (Shelf.rows (.conjLeft old)
    (fun hit => Shelf.raiseTree (Vault.longer log z) (Nested.appendLog z hit))) (.conjRight old)

def insert (old : Proof Δ (rows k N table p b log labels tape y ctx xs cs))
    (h : Proof Δ (valid k N table p b log labels tape y f x c)) :
    Proof Δ (rows k N table p b log labels tape y (TreeScan.push f ctx) (TreeScan.push x xs) (TreeScan.push c cs)) := by
  have guards := Proof.conjLeft (Proof.conjRight h)
  have checks := Proof.conjRight (Proof.conjRight h)
  have tests := Proof.conjRight checks
  have prior := Proof.conjRight old
  have both := Proof.conjLeft prior
  have tail := Proof.conjRight prior
  exact .conjIntro (Shelf.insert (.conjLeft old) (.conjLeft h))
    (.conjIntro (.conjIntro
      (Ledger.Physical.add (.conjLeft both) (.conjLeft (.conjLeft guards)))
      (TreeCheck.add (.conjRight both) (.conjRight (.conjLeft guards))))
    (.conjIntro (Deep.add (.conjLeft tail) (.conjRight guards))
      (Vault.includeHead (.conjRight tail) (.conjLeft checks) (.conjLeft tests) (.conjRight tests))))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
