import TimeTravelZF.BoundaryTITowerLater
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

structure Journal (n : Nat) where
  log : Term n
  dir : Directory n

def Journal.keep (log : Term n) : Journal n := ⟨log,fun _ => (.zero,.zero)⟩

def Journal.join (cut : Nat) (l r : Journal n) : Journal n :=
  ⟨r.log,fun j => if j < cut then l.dir j else r.dir j⟩

/-- Both children use the same charged pair. The right child starts
at the journal produced by the left child. -/
def write (G : Site n) (D : PairData n) (log w : Term n) (σ : Nat → Num) (z : Term n)
    (i : Nat) (A : Signed.Formula) : Journal n :=
  match A with
  | .atom _ => .keep log
  | .neg B =>
    let r := fresh G D log w (quoted σ B) (i+3)
    ⟨appendSlot log r,fun _ => (r.value,r.pointer)⟩
  | .conj B C =>
    let cut := i+2+(Answers.table B).length
    let l := write G D log w σ (fst z) (i+2) B
    l.join cut (write G D l.log w σ (snd z) cut C)
  | .ex B => write G D log (Env.extended true w (fst z)) (Aux.under σ) (snd z) (i+2) B
termination_by structural A

def grows (G : Site n) (D : PairData n) (log w : Term n) (σ : Nat → Num) (z : Term n)
    (i : Nat) (A : Signed.Formula) : Later log (write G D log w σ z i A).log := by
  match A with
  | .atom _ => exact .same _
  | .neg B => exact .append _ (.same _)
  | .conj B C =>
    let l := write G D log w σ (fst z) (i+2) B
    exact (grows G D log w σ (fst z) (i+2) B).chain
      (grows G D l.log w σ (snd z) (i+2+(Answers.table B).length) C)
  | .ex B => exact grows G D log (Env.extended true w (fst z)) (Aux.under σ) (snd z) (i+2) B
termination_by structural A

def agreesOn (dir localDir : Directory n) (i : Nat) (A : Signed.Formula) :=
  ∀ j, i ≤ j → j < i + (Answers.table A).length → dir j = localDir j

theorem lengthAtLeast (A : Signed.Formula) : 2 ≤ (Answers.table A).length := by
  rw [Answers.table.eq_def,List.length_cons,List.length_cons]; omega

theorem agreesOn.split {dir : Directory n} {l r : Journal n}
    (h : agreesOn dir (l.join (i+2+(Answers.table A).length) r).dir i (.conj A B)) :
    agreesOn dir l.dir (i+2) A ∧ agreesOn dir r.dir (i+2+(Answers.table A).length) B := by
  unfold agreesOn at h
  rw [Answers.table.eq_def,List.length_cons,List.length_cons,List.length_append] at h
  constructor
  · intro j lo hi
    exact (h j (by omega) (by omega)).trans (ite_eq_left hi)
  · intro j lo hi
    exact (h j (by omega) (by omega)).trans (ite_eq_right (by omega))

end Tower

end TimeTravelZF.Inaccessible.Induction.NumericBridge
