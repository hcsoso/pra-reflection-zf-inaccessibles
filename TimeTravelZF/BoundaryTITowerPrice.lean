import TimeTravelZF.BoundaryTITowerSend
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

def grade : Signed.Formula → Nat
  | .atom _ => 0
  | .neg B => grade B + 1
  | .conj B C => max (grade B) (grade C)
  | .ex B => grade B

theorem grade_eq (A : Signed.Formula) (σ : Nat → Num) :
    sourceGrade (ArithTransfer.numeric σ A) = grade A := by
  induction A generalizing σ with
  | atom d => cases d <;> rfl
  | _ => simp only [ArithTransfer.numeric,sourceGrade,grade, *]

theorem noObjects (A : Signed.Formula) (σ : Nat → Num) :
    (ArithTransfer.numeric σ A).obj = 0 := by
  induction A generalizing σ with
  | atom d => cases d <;> rfl
  | _ => simp [ArithTransfer.numeric,F.obj, *]

theorem subgrade (pos : Position T i A) : grade A ≤ grade T := by
  have h := List.mem_of_getElem? pos.positive
  clear pos
  induction T with
  | atom d =>
    rw [Answers.table] at h
    simp [Answers.Entry.mk.injEq] at h
    subst A
    exact Nat.le_refl _
  | neg B ih | ex B ih =>
    rw [Answers.table] at h
    simp only [List.mem_cons,Answers.Entry.mk.injEq] at h
    rcases h with ⟨_,rfl⟩ | ⟨e,_⟩ | h
    · exact Nat.le_refl _
    · cases e
    · have l := ih h
      simp only [grade]; omega
  | conj B C ih jh =>
    rw [Answers.table] at h
    simp only [List.mem_cons,List.mem_append,Answers.Entry.mk.injEq] at h
    rcases h with ⟨_,rfl⟩ | ⟨e,_⟩ | h | h
    · exact Nat.le_refl _
    · cases e
    · exact Nat.le_trans (ih h) (Nat.le_max_left _ _)
    · exact Nat.le_trans (jh h) (Nat.le_max_right _ _)

def price (pos : Position T i A) (σ : Nat → Num)
    (room : Proof Δ (Internal.lower N (.numeral (grade T + 2)))) :
    Proof Δ (Internal.lower N (.unary .succ (Funding.required (quoted σ A)))) := by
  have upper := Proof.conjRight (Loaded.quoteRank (Δ := Δ) (ArithTransfer.numeric σ A))
  rw [grade_eq] at upper
  exact extendBound room (incBound (incBound (extendBound
    (Raise.numeralLe _ _ (subgrade pos)) upper)))

end Tower

end TimeTravelZF.Inaccessible.Induction.NumericBridge
