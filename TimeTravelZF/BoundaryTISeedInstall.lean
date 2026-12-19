import TimeTravelZF.BoundaryTISeedAdapt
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

open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded renaming anchors → seedPair, initAt → seedInit
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming rootFor → rootData
open Reindex (emptyFrame compiledTable)

structure Base (n : Nat) where
  log : Term n
  shelf : Term n
  ctx : Term n
  xs : Term n
  cs : Term n

def Base.checks (B : Base n) (k : Nat) (M : Funded.Model) (pol : Program 3)
    (a labels tape : Term n) :=
  let g := M.input k a
  let src := Batch.Mixed.now k pol g .zero
  rows k (header g).budget (compiledTable (M.program k) a) src.log src.board
    B.log labels tape emptyFrame B.ctx B.xs B.cs

def Base.append (B : Base n) (k : Nat) (g f : Term n) : Base n :=
  let N := (header g).budget
  let x := keyAtRoot k g
  let z := marker k g
  let u := priorBoard k g
  let l := (header g).height
  let e := entryAt 11 k N x z u l (tickAt k g 2) (tickAt k g 3) B.log emptyFrame f
  ⟨logged 11 k N x z u (tickAt k g 2) (tickAt k g 3) B.log emptyFrame f,
    snoc B.shelf .zero,TreeScan.push (Exit.neg f) B.ctx,
    TreeScan.push e.value B.xs,TreeScan.push e.cert B.cs⟩

def install (B : Base n) (M : Funded.Model) (pol : Program 3)
    (ok : M.sentence.arity ≤ ts.length)
    (old : Proof Δ (B.checks k M pol a labels tape)) :
    Proof Δ ((B.append k (M.input k a) (Specialize.actual M.sentence ts)).checks
      k M pol a labels tape) :=
  mount ok (seedPair M k pol a) (fieldLive k _) (numericalPrice M k a ts) old

def blank : Base n := ⟨.zero,.zero,.zero,.zero,.zero⟩

def zero (M : Funded.Model) (pol : Program 3) (a labels tape : Term n)
    (ok : M.sentence.arity ≤ ts.length) :
    Proof Δ ((blank.append 0 (M.input 0 a) (Specialize.actual M.sentence ts)).checks
      0 M pol a labels tape) :=
  install blank M pol ok (empty _ _ _ _ _ _ _ _ _)

def previous (M : Funded.Model) (j : Nat) (a : Term n) : Base n :=
  let g := M.input (j+1) a
  let im := Journal.startImage j
  ⟨Loaded.read g im.log,Loaded.read g im.shelf,Loaded.read g im.ctx,
    Loaded.read g im.xs,Loaded.read g im.cs⟩

def policy (M : Funded.Model) (j : Nat) (run reply : Program 3) :=
  Block.policyAt (j+1) (seedInit M (j+1) (Journal.startImage j)) run reply

def before (M : Funded.Model) (j : Nat) (run reply : Program 3) (a : Term n) :
    let pol := policy M j run reply
    let labels := Labels.initial (j+1) pol (M.input (j+1) a)
    Proof Δ ((previous M j a).checks (j+1) M pol a labels Journal.blanks) := by
  have data := rootData (Δ := Δ) M run reply j a
  have old := Proof.conjRight (Proof.conjRight data)
  have tail := Proof.conjRight (Proof.conjRight old)
  have guards := Proof.conjRight (Proof.conjRight tail)
  exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft tail)
    (.conjIntro (.conjRight (.conjLeft (.conjRight tail)))
      (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight guards)))))))))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
