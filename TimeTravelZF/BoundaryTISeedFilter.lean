import TimeTravelZF.BoundaryTISeedReplyFiles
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

open Permit (PageTest.holds)
open TimeTravelZF.Inaccessible.Induction.NumericBridge
open Permit
variable {G : Tower.Site n} {D : Tower.PairData n}

def filtered (k : Nat) (N p b labels log : Term n) :=
  Formula.conj (SetLog.valid N (snapshot k p b) labels log)
    (PageTest.holds (Collect.program k) N p log)

def leaveSets {m₀ : Nat} (big : 5 < m₀) (x z u a d y f : Term n)
    (old : Proof Δ (SetLog.valid N (snapshot k p b) labels log)) :
    Proof Δ (SetLog.valid N (snapshot k p b) labels (logged m₀ k N x z u a d log y f)) := by
  let t := stamp m₀ k N x z u a d y
  have h := Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t))))
  have q := Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail h)))
  have frame := Annotation.head (Annotation.tail q)
  have tag := (mapOne .leftCode frame).eqTrans (pairFields.left _ _)
  exact SetLog.skip old (Permit.skip big tag (reference log f .zero .zero .zero))

def filterOne {m₀ : Nat} (big : 9 < m₀+1) (x z u a d y f : Term n)
    (old : Proof Δ (filtered k N p b labels log)) :
    Proof Δ (filtered k N p b labels (logged (m₀+1) k N x z u a d log y f)) := by
  let t := stamp (m₀+1) k N x z u a d y
  let r := reference log f .zero .zero .zero
  have mode := modeOf (Δ := Δ) m₀ k N x z u a d y
  refine .conjIntro (leaveSets (by omega) x z u a d y f (.conjLeft old))
    (PageTest.append (.conjRight old) (Collect.install (t := t) (r := r) (.refl _) ?_))
  refine .impIntro (.conjIntro ?_ (.conjIntro ?_ ?_))
  all_goals
    refine .impIntro (.absurd (.impElim (Anchor.distinct (m₀+1) _ ?_)
      ((PRA.under _ (PRA.under _ mode.symmEq)).eqTrans assumeEq)))
    omega

def filterReply {log : Term n} (G : Tower.Site n) (D : Tower.PairData n)
    (i : Nat) (w z : Term n) (A : Signed.Formula)
    (old : Proof Δ (filtered G.level G.budget G.pages G.board labels log)) :
    Proof Δ (filtered G.level G.budget G.pages G.board labels
      (Tower.write G D log w Signed.Term.var z i A).log) := by
  match A with
  | .atom _ => exact old
  | .neg B =>
    exact filterOne (m₀ := 10+(i+2)) (by omega) D.key D.mark D.page D.first
      D.second w (quoted Signed.Term.var B) old
  | .conj B C =>
    have first := filterReply G D (i+2) w (fst z) B old
    exact filterReply G D (i+2+(TimeTravelZF.Inaccessible.Induction.Answers.table B).length)
      w (snd z) C first
  | .ex B =>
    rw [Tower.write,Matrix.underVar]
    exact filterReply G D (i+2) (Env.extended true w (fst z)) (snd z) B old
termination_by structural A

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
