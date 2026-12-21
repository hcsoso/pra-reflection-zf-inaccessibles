import TimeTravelZF.CertificateReplyOutcome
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

open Path.Retain
open Outer.Numeric Outer.Numeric.DownLeaf
variable {fuel test : Program 1} {o q : Output n}

def atomic {i : Nat} (lo : 5 < i) (hi : i < 8)
    (old : Proof Δ (stock G test fuel scanner a labels tape log shelf))
    (h : Proof Δ (Truth.holds w (tagTerm i f))) :
    Proof Δ (outcome G test fuel scanner a labels tape log log shelf w (tagTerm i f)
      (Tower.Runtime.leaf w (tagTerm i f) .zero .zero)) :=
  .conjIntro (identity log) (.conjIntro old (.conjIntro (stableAtom lo hi h)
    (protectAtom (j := i) (by omega) hi)))

def conjunction {left right more : Term n}
    (l : Proof Δ (outcome G test fuel scanner a labels tape log left shelf w f o))
    (m : Proof Δ (outcome G test fuel scanner a labels tape left right more w g q)) :
    Proof Δ (outcome G test fuel scanner a labels tape log right more w (joinCode 9 f g)
      (Tower.Runtime.both w f g o q)) :=
  .conjIntro (Tower.Runtime.chain l.conjLeft m.conjLeft) (.conjIntro m.conjRight.conjLeft
    (.conjIntro (stablePair l.conjRight.conjRight.conjLeft m.conjLeft m.conjRight.conjRight.conjLeft)
      (protectPair l.conjRight.conjRight.conjRight m.conjRight.conjRight.conjRight)))

def existential (t : Term n)
    (v : Proof Δ (outcome G test fuel scanner a labels tape log h shelf (Env.extended true w t) f o)) :
    Proof Δ (outcome G test fuel scanner a labels tape log h shelf w (tagTerm 11 f)
      (Tower.Runtime.pack w f t o)) :=
  .conjIntro v.conjLeft (.conjIntro v.conjRight.conjLeft
    (.conjIntro (stableNumber t v.conjRight.conjRight.conjLeft)
      (protectNumber v.conjRight.conjRight.conjRight)))

def relabel (eq : Proof Δ (.eq f g))
    (v : Proof Δ (outcome G test fuel scanner a labels tape log h shelf w g o)) :
    Proof Δ (outcome G test fuel scanner a labels tape log h shelf w f o) := by
  have u := v.conjRight.conjRight
  refine .conjIntro v.conjLeft (.conjIntro v.conjRight.conjLeft
    (.conjIntro (.conjIntro ?_ u.conjLeft.conjRight) (retag eq u.conjRight)))
  refine .allIntro (.impIntro ?_)
  have ext : Proof (extendsLog (rise h) (.var 0) :: Δ.map Formula.weaken)
      (extendsLog (rise h) (.var 0)) := .logical (.premise .zero)
  have body := realize (PRA.under _ (liftTree u.conjLeft.conjLeft)) ext
  exact Parametric.relabel (.refl _) (PRA.under _ (Provenance.Frozen.Registers.liftProof eq).symmEq)
    (.refl _) body

end NumericalReply
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed