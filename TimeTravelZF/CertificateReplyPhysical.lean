import TimeTravelZF.CertificateJournalIntact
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


namespace Physical
def relabelOutput (eq : Proof Δ (.eq f g))
    (v : Proof Δ (validOutput G labels tape log w g o)) :
    Proof Δ (validOutput G labels tape log w f o) := by
  refine .conjIntro (.conjIntro ?_ v.conjLeft.conjRight) (retag eq v.conjRight)
  refine .allIntro (.impIntro ?_)
  have ext : Proof (extendsLog (rise log) (.var 0) :: Δ.map Formula.weaken)
      (extendsLog (rise log) (.var 0)) := .logical (.premise .zero)
  have body := realize (PRA.under _ (liftTree v.conjLeft.conjLeft)) ext
  exact Parametric.relabel (.refl _) (PRA.under _ (Provenance.Frozen.Registers.liftProof eq).symmEq)
    (.refl _) body

def start {i : Nat} (lo : 5 < i) (hi : i < 8)
    (eq : Proof Δ (.eq f (tagTerm i g))) (h : Proof Δ (Truth.holds w f)) :
    Proof Δ (validOutput G labels tape log w f
      (Tower.Runtime.leaf w (tagTerm i g) .zero .zero)) := by
  have v : Proof Δ (Truth.holds w (tagTerm i g)) :=
    Truth.change (mapTwo (Library.Partial.Walk.run true) eq (.refl _)) h
  exact relabelOutput eq (.conjIntro (stableAtom lo hi v) (protectAtom (j := i) (by omega) hi))

def combine {left right : Term n}
    (eq : Proof Δ (.eq a (joinCode 9 f g)))
    (l : Proof Δ (validOutput G labels tape left w f o))
    (ext : Proof Δ (extendsLog left right))
    (r : Proof Δ (validOutput G labels tape right w g q)) :
    Proof Δ (validOutput G labels tape right w a (Tower.Runtime.both w f g o q)) :=
  relabelOutput eq (.conjIntro (stablePair l.conjLeft ext r.conjLeft)
    (protectPair l.conjRight r.conjRight))

def enclose (eq : Proof Δ (.eq a (tagTerm 11 f)))
    (v : Proof Δ (validOutput G labels tape log (Env.extended true w t) f o)) :
    Proof Δ (validOutput G labels tape log w a (Tower.Runtime.pack w f t o)) :=
  relabelOutput eq (.conjIntro (stableNumber t v.conjLeft) (protectNumber v.conjRight))

end Physical
end NumericalReply
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
