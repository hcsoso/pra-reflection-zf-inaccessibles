import TimeTravelZF.CertificateSessionHistoryStartTowerBase
import TimeTravelZF.CertificateSessionHistoryStartTowerTruth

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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.Blocked.ArithmeticLeaf (readTruth)
open ControllerSite (fromTower)

def noTower (M : Model) (k : Nat) (init : Program 1) (rest : Program 3)
    (eq : M.catalogue = Volume.bodies (Matrix.book T₀ ok))
    (disabledAt : Proof Δ (disabled (Volume.controller k T₀ ok) u))
    (sets : Proof Δ (.conj (ruleAt (Leaf.rule 18 Leaf.insertKeys) (.zero 3) u).neg
      (ruleAt Replace.rule (.zero 3) u).neg))
    (checked : Proof Δ (readTruth u))
    (three : let q := Volume.controller k T₀ ok
             Proof Δ (.conj (ruleAt TreeScan.Inst.rule q u).neg
               (.conj (ruleAt splitRule q u).neg (ruleAt clashRule q u).neg)))
    (miss : Proof Δ (Hit (literalTable M k init rest T₀ ok) u).neg) :
    Proof Δ (TreeScan.provesAt (rules k.pred) (nodeOf u) (contextOf u)).neg := by
  let base := literalTable M k init rest T₀ ok
  have stuck := stopSix M k init rest rest disabledAt sets three
  have reached {P : Formula n} {s : Site} (loc : Listed k (Matrix.book T₀ ok) s)
      (hit : ControllerSite.At (Volume.controller k T₀ ok) (P :: Δ) u s) : Proof (P :: Δ) .falsum := by
    refine quotedCases (PRA.under _ stuck) hit ?_ ?_
    · intro A t o d Γ shape
      subst s
      exact .impElim (PRA.under P miss) (atWitness (stock base).entry loc hit)
    · intro atSite terminalAtSite
      obtain ⟨tree,o,d,Γ⟩ := s
      cases tree
      case instanceN =>
        exact .impElim (PRA.under P miss) (atInstance (stock base).entry loc atSite)
      all_goals exact .impElim (PRA.under P miss) (terminalTruth base eq (PRA.under P checked) loc atSite terminalAtSite)
  refine sourceCases stuck ⟨?_,?_,?_,?_⟩
  · intro e mem _
    let P := Numeric.ArithmeticLeaf.matchesAt e (nodeOf u) (contextOf u)
    have inc : e ∈ Numeric.ArithmeticLeaf.catalogue k := List.mem_append_left _ mem
    refine .impIntro (.absurd (.impElim (PRA.under P miss) (fromStock base ?_)))
    exact stockTruth base e (List.mem_append_right _ (List.mem_append_right _ inc))
      (PRA.under P checked) (.logical (.premise .zero))
  · intro q br term
    let P := ruleAt q Replace.scanner u
    have hit : Proof (P :: Δ) P := .logical (.premise .zero)
    refine .impIntro (.absurd (.impElim (PRA.under P miss) ?_))
    cases br
    case trans => exact direct9 base hit
    case edge => exact direct8 base hit
    case roof => exact direct5 base hit
    case freshLeaf => exact direct4 base (Numeric.FreshBank.sourceHit hit)
    all_goals exact False.elim (by cases term)
  · apply Library.useChecked
    intro idx p lt z path valid
    let A := Formula.conj (.eq (nodeOf u) (Library.address (idx,p)))
      (.eq (TreeScan.ctx (nodeOf u)) (contextOf u))
    have h := Quoted.ordinary (k := k) (u := u) idx lt path valid
      (show Proof (A :: Δ) A from .logical (.premise .zero))
    exact .impIntro (reached (.ordinary lt path) (fromTower (sourcePromotion k T₀ ok) h))
  · intro p z path valid
    let A := Formula.conj (.eq (nodeOf u) (Library.Encode.code z)) (.eq (contextOf u) (val (Library.Encode.env z.gamma)))
    have h := Quoted.tower (k := k) (u := u) path valid (show Proof (A :: Δ) A from .logical (.premise .zero))
    exact .impIntro (reached (.tower path) (fromTower (sourcePromotion k T₀ ok) h))

end TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.Registers
