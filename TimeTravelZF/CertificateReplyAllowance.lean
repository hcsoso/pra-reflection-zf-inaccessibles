import TimeTravelZF.CertificateReplyComposition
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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve
open Denials (rank negRank pairRank binderRank)

def allowance (G : Site n) (D : PairData n) (f : Term n) :=
  Formula.conj (Internal.lower (Frame.fuel D.page) (rank f))
    (Internal.lower G.budget (required f))

def restrict (h : Proof Δ (allowance G D f)) (e : Proof Δ (Internal.lower (rank f) (rank g))) :
    Proof Δ (allowance G D g) :=
  .conjIntro (extendBound h.conjLeft e) (extendBound h.conjRight (incBound e))

def split (h : Proof Δ (allowance G D (joinCode 9 f g))) :
    Proof Δ (.conj (allowance G D f) (allowance G D g)) := by
  have bounds := maxBounds (Δ := Δ) (rank f) (rank g)
  exact .conjIntro
    (restrict h (replaceBound (pairRank f g).symmEq (.refl _) bounds.conjLeft))
    (restrict h (replaceBound (pairRank f g).symmEq (.refl _) bounds.conjRight))

def openNumber (h : Proof Δ (allowance G D (tagTerm 11 f))) : Proof Δ (allowance G D f) :=
  restrict h (replaceBound (binderRank 1 f).symmEq (.refl _) (withinSelf _))

def charge (h : Proof Δ (allowance G D (tagTerm 8 f))) :
    Proof Δ (.conj (Internal.lower (Frame.fuel D.page) (required f))
      (Internal.lower G.budget (.unary .succ (required f)))) :=
  .conjIntro (replaceBound (.refl _) (negRank f) h.conjLeft)
    (replaceBound (.refl _) (mapOne .succ (negRank f)) h.conjRight)

variable {test fuel : Program 1}
def spend (j : Term n)
    (old : Proof Δ (stock G test fuel scanner a labels tape log shelf))
    (data : Proof Δ (D.ready G)) (env : Proof Δ (Env.live D.key (Env.obj w)))
    (h : Proof Δ (allowance G D (tagTerm 8 f)))
    (free : Proof Δ (clean G f (Env.obj (receiver (issuedKey j) w)) w)) :
    let r := allocate G D log w f (issuedKey j)
    Proof Δ (outcome G test fuel scanner a labels tape log (pushRow G D log w f j)
      (snoc shelf .zero) w (tagTerm 8 f) (Tower.Runtime.leaf w (tagTerm 8 f) r.value r.pointer)) :=
  respond j old data env (charge h).conjLeft (charge h).conjRight free

end NumericalReply
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed