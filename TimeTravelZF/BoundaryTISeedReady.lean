import TimeTravelZF.BoundaryTISeedInstall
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
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming rootFor → rootData
open Reindex (emptyFrame compiledTable)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book renaming initialSite → enterSite
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected renaming localSite → mountedSite
open TimeTravelZF.Inaccessible.Induction (Denial.context)
open Arithmetic.Stopping
variable {m : Nat}

def initialBase (M : Funded.Model) (a : Term n) : Nat → Base n
  | 0 => blank
  | j+1 => previous M j a

def initialPolicy (M : Funded.Model) (run reply : Program 3) : Nat → Program 3
  | 0 => run
  | j+1 => policy M j run reply

def seedRows (M : Funded.Model) (run reply : Program 3) (k : Nat) (a : Term n) :
    let pol := initialPolicy M run reply k
    let labels := Labels.initial k pol (M.input k a)
    let B := initialBase M a k
    Proof Δ (.conj (.eq B.ctx (TimeTravelZF.Inaccessible.Induction.Denial.context k)) (B.checks k M pol a labels Journal.blanks)) := by
  cases k with
  | zero => exact .conjIntro (.refl _) (empty _ _ _ _ _ _ _ _ _)
  | succ j => exact .conjIntro (.conjLeft (rootData M run reply j a)) (before M j run reply a)

def baseAt (k : Nat) (T : Signed.Formula) (ok : T.arity ≤ m) :=
  let M := Funded.model T ok
  let a := Funded.term k T ok
  (initialBase M a k).append k (M.input k a) (Specialize.actual T (Reflection.variables m))

def ready (k : Nat) (run reply : Program 3) (T : Signed.Formula) (ok : T.arity ≤ m) :=
  let M := Funded.model T ok
  let a := Funded.term k T ok
  let B := baseAt k T ok
  let pol := initialPolicy M run reply k
  let g := M.input k a
  let labels := Labels.initial k pol g
  Formula.conj (Volume.checkedSeed k T ok)
    (.conj (B.checks k M pol a labels Journal.blanks)
      (mountedSite M k (Volume.controller k T ok) a (compiledTable (M.program k) a)
        .zero (M.tree k a) emptyFrame B.ctx (Batch.Mixed.now k pol g .zero)))

def prepare (k : Nat) (run reply : Program 3) (T : Signed.Formula) (ok : T.arity ≤ m)
    {Γ : List (Formula (m+1))} (seed : Proof Γ (Volume.checkedSeed k T ok)) :
    Proof Γ (ready k run reply T ok) := by
  let M := Funded.model T ok
  let a := Funded.term k T ok
  let pol := initialPolicy M run reply k
  have prev := seedRows (Δ := Γ) M run reply k a
  have mounted := install (initialBase M a k) M pol (Specialize.arity T ok) (Proof.conjRight prev)
  have ctxEq : Proof Γ (.eq (baseAt k T ok).ctx (Specialize.context k T (Reflection.variables m))) :=
    mapTwo .nodeCode (.refl _) (.conjLeft prev)
  let σ : Fin 1 → Term (m+1) := Fin.cases a Fin.elim0
  have e : Proof Γ (.eq (M.tree k a) a) := .equation (.proj 0 σ)
  have h := Reader.change e.symmEq (.refl .zero) (Proof.conjLeft seed)
  exact .conjIntro seed (.conjIntro mounted (enterSite M pol
    (TreeScan.transport (.refl _) ctxEq (.conjLeft h)) (.conjRight h)))

def prepareInPRA (k : Nat) (run reply : Program 3) (T : Signed.Formula) (ok : T.arity ≤ m) :
    Proof [] (Formula.close (m+1)
      (.imp (Theory.premise k m T) (.imp (NumberTerms.formula (Reflection.variables m) T).neg
        (ready k run reply T ok)))) :=
  Proof.close (.impIntro (.impIntro (prepare k run reply T ok
    (Volume.startAt k T ok (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
