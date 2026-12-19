import TimeTravelZF.BoundaryTITowerJournal
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.NumericBridge
open Arithmetic Arithmetic.Program PRLogic PRA Aux
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library Library.Encode Source.Quote
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}
  {xs : List (Term n)} {σ : Nat → Num} {d : Nat} {D : Signed.Atom}
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan Lowering
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
variable {N p s log f g c u a b : Term n} {A B : Signed.Formula}
open Inputs.Archive Inputs.Archive.Links
open Inputs ProofTree
open Cert (header)
open Track.Batch (baseAt testAt)
variable {z : Term n} {i : Nat}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Ledger
variable {k : Nat} {tab board bound labels : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
namespace Tower
variable {G : Site n} {T : Signed.Formula}
open Deduction.Permanent
open Track.Batch (noteAt refAt images)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth
open Aux.Replay (sourceGrade)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least
open TreeScan.Travel.Grid
open Merge.Reserve.History.Generate.Command

variable {D : PairData n}

def written {w z log : Term n} {σ : Nat → Num} {i : Nat}
    (dir : Directory n) (A : Signed.Formula) (pos : Position T i A)
    (room : Proof Δ (Internal.lower G.budget (.numeral (grade T + 2))))
    (data : Proof Δ (D.ready G)) (env : Proof Δ (Env.live D.key (Env.obj w)))
    (later : Later (write G D log w σ z i A).log G.log)
    (slice : agreesOn dir (write G D log w σ z i A).dir i A) :
    Proof Δ (files G.level G.budget G.table G.pages G.board (snapshot G.level G.pages G.board)
      G.log (size G.log) dir w σ z i A) := by
  match A with
  | .atom _ => exact .refl _
  | .neg B =>
    have len := lengthAtLeast B
    have atSlot := slice (i+3) (by omega) (by
      rw [Answers.table.eq_def,List.length_cons,List.length_cons]; change i+3 < i + ((Answers.table B).length+1+1); omega)
    have new := appendFresh log (i+3) data env (price pos.neg σ room)
    have final := persist later new
    rw [files,atSlot]
    exact Slot.useSaved final
  | .conj B C =>
    let l := write G D log w σ (fst z) (i+2) B
    let cut := i+2+(Answers.table B).length
    let r := write G D l.log w σ (snd z) cut C
    have cover := agreesOn.split (l := l) (r := r) slice
    have le := (grows G D l.log w σ (snd z) cut C).chain later
    exact .conjIntro
      (written (log := log) (z := fst z) (σ := σ) dir B pos.left room data env le cover.1)
      (written (log := l.log) (z := snd z) (σ := σ) dir C pos.right room data env later cover.2)
  | .ex B =>
    have live := Env.liveMap (Proof.conjLeft (Env.extendEq true w (fst z))) env
    refine written (log := log) (z := snd z) (σ := Aux.under σ) dir B pos.ex room data live later ?_
    intro j lo hi
    exact slice j (by omega) (by rw [Answers.table.eq_def,List.length_cons,List.length_cons]; change j < i + ((Answers.table B).length+1+1); omega)
termination_by structural A

end Tower

end TimeTravelZF.Inaccessible.Induction.NumericBridge
