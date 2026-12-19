import TimeTravelZF.BoundaryTIProvenanceWrite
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

def previousTruth (M : Funded.Model) (run reply : Program 3) (k : Nat) (a : Term n) :
    Proof Δ (intact (priorGate M k) M.sentence (initialBase M a k).log) := by
  cases k with
  | zero => exact TimeTravelZF.Inaccessible.Induction.Stored.empty _
  | succ j =>
    have data := rootData (Δ := Δ) M run reply j a
    have saved := Proof.conjLeft (Proof.conjRight data)
    have fields := Proof.conjLeft saved
    exact importRows M.sentence (.conjLeft (.conjRight (.conjRight (.conjRight fields))))

def truth (k : Nat) (run reply : Program 3) (T : Signed.Formula) (ok : T.arity ≤ m)
    {Γ : List (Formula (m+1))}
    (no : Proof Γ (NumberTerms.formula (Reflection.variables m) T).neg) :
    Proof Γ (intact (priorGate (Funded.model T ok) k) T (baseAt k T ok).log) := by
  let M := Funded.model T ok
  let a := Funded.term k T ok
  let g := M.input k a
  exact TimeTravelZF.Inaccessible.Induction.Provenance.root (Specialize.arity T ok)
    (previousTruth M run reply k a) no k (header g).budget (keyAtRoot k g) (marker k g)
      (priorBoard k g) (tickAt k g 2) (tickAt k g 3) emptyFrame

def trusted (k : Nat) (run reply : Program 3) (T : Signed.Formula) (ok : T.arity ≤ m) :=
  Formula.conj (ready k run reply T ok) (intact (priorGate (Funded.model T ok) k) T (baseAt k T ok).log)

def trustedInPRA (k : Nat) (run reply : Program 3) (T : Signed.Formula) (ok : T.arity ≤ m) :
    Proof [] (Formula.close (m+1)
      (.imp (Theory.premise k m T) (.imp (NumberTerms.formula (Reflection.variables m) T).neg
        (trusted k run reply T ok)))) :=
  Proof.close (.impIntro (.impIntro (.conjIntro (prepare k run reply T ok
    (Volume.startAt k T ok (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
    (truth k run reply T ok (.logical (.premise .zero))))))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
