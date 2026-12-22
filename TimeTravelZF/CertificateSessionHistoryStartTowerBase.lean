import TimeTravelZF.BoundaryTIProvenanceFrozenResolveAll

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.Registers
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan TreeScan.Separate
open TreeScan.Travel TreeScan.Travel.Agreement
open Inputs Inputs.Archive Inputs.Archive.Links
open Inaccessible.Induction.Transfer
open Inaccessible.Induction.Transfer.Funded (Model)
open TreeScan.Library
open TreeScan.Library.Encode (val)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer renaming detect → testRule
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Read renaming detect → testRead, subject → nodeOf, context → contextOf
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth (switchScanner)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.Blocked.Complete
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.Blocked (atWitness atInstance)
open Theory.Compile.TowerReplay (rules)
variable {n k m : Nat} {Δ : List (Formula n)} {u : Term n}
variable {M : Model} {init : Program 1} {rest scanner : Program 3}
variable {T₀ : Signed.Formula} {ok : T₀.arity ≤ m} {site : Site}
set_option maxHeartbeats 1350000
set_option maxRecDepth 5300
set_option pp.maxSteps 165

def stopEither {f g : Program 1}
    (left : Proof Δ (Formula.eq (.unary f u) .one).neg)
    (right : Proof Δ (Formula.eq (.unary g u) .one).neg) :
    Proof Δ (Formula.eq (.unary (Program.ifOne f f g) u) .one).neg := by
  let A := Formula.eq (.unary (Program.ifOne f f g) u) .one
  have step : Proof (A :: Δ) (.eq (.unary (Program.ifOne f f g) u) (.unary g u)) :=
    TreeScan.Orient.selectNo (PRA.under A left) (.refl _)
  exact .impIntro (.impElim (PRA.under A right) (step.symmEq.eqTrans assumeEq))

def stopRule {q : Program 3} (h : Proof Δ (ruleAt q scanner u).neg) :
    Proof Δ (Formula.eq (.unary (ruleGate q scanner) u) .one).neg :=
  .impIntro (.impElim (PRA.under _ h) ((testRule q scanner u).take (.logical (.premise .zero))))

def stopSix (M : Model) (k : Nat) (init : Program 1) (rest fallback : Program 3)
    (off : Proof Δ (disabled scanner u))
    (sets : Proof Δ (.conj (ruleAt (Leaf.rule 18 Leaf.insertKeys) (.zero 3) u).neg
      (ruleAt Replace.rule (.zero 3) u).neg))
    (three : Proof Δ (.conj (ruleAt TreeScan.Inst.rule scanner u).neg
      (.conj (ruleAt splitRule scanner u).neg (ruleAt clashRule scanner u).neg))) :
    Proof Δ (unresolved M k init rest fallback scanner u) := by
  have read : Proof Δ (Formula.eq (.unary (Read.gate scanner) u) .one).neg :=
    .impIntro (.impElim (PRA.under _ (.conjLeft off)) ((testRead scanner u).take (.logical (.premise .zero))))
  have repl : Proof Δ (ruleAt Replace.rule scanner u).neg :=
    .impIntro (.impElim (PRA.under _ (.conjRight sets)) (switchScanner (.logical (.premise .zero))))
  have ins : Proof Δ (ruleAt (Leaf.rule 18 Leaf.insertKeys) scanner u).neg :=
    .impIntro (.impElim (PRA.under _ (.conjLeft sets)) (switchScanner (.logical (.premise .zero))))
  have tail := Proof.conjRight off
  have more := Proof.conjRight tail
  exact .conjIntro (stopEither (stopEither read (stopEither (stopRule (.conjLeft tail))
    (stopEither (stopRule (.conjLeft more)) (stopRule (.conjRight more)))))
    (stopEither (stopRule repl) (stopRule ins)))
    (.conjIntro (.conjRight (.conjRight three))
      (.conjIntro (.conjLeft (.conjRight three)) (.conjLeft three)))

end TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.Registers
