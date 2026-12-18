import TimeTravelZF.BoundaryTableNestedLinkedRepeat
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace TableCopy

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Row n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

namespace Fresh
variable {shelf : Term n}
open Lowering

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.Positive.FirstCut (pairCommand pairEq)
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

namespace Dispatch

namespace Decode
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (proofValue)

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutWidth)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control renaming recover → recoverCurrent
variable {scanner : Program 3}

namespace SourceLog

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutGrade)

namespace Schedule

namespace Controller
variable {emit : Program 3}

namespace Labels
open Transfer.Dest
open Cert.Vault.Special.Mixed (selectLive selectZero)
open Depth.Ledger
variable {labels : Term n}

namespace Active
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
open Nested.Right (moved projections renew)


namespace Edges
open Travel.Birth (boundedEdge)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge birthEdge chargeEdge)
open Ledger.Facts (pt)

namespace Source

namespace Selected
open Separate
open Support.Check.Origin (leftHole rightHole)

namespace Head
variable {op : Program 2}

def guards (labels s c : Term n) := Formula.conj (Ledger.Physical.ok s c) (TreeCheck.ok labels s c)

/-- The two certificates can have different frames and shapes. They
certify the same value, so the existential witness agrees literally. -/
def Lift (Δ : List (Formula n)) (op : Program 2) (N p s log labels g : Term n) :=
  ∀ {y v f x c d : Term n}, Proof Δ (Ledger.Floyd.physical s) →
    Proof Δ (Restore.relation s y v g f) →
    Proof Δ (Parametric.valid op N p s log y g x c) →
    Proof Δ (Parametric.valid op N p s log v f x d) →
    Proof Δ (Ledger.Physical.ok s c) → Proof Δ (guards labels s d)

def read (old : Proof Δ (Parametric.valid op N p s log y f x c))
    (ok : Proof Δ (Ledger.Physical.ok s c)) :
    Proof Δ (Ledger.Physical.check s y f (Ledger.Physical.value s (TreeScan.lhs c))
      (Ledger.Physical.value s (TreeScan.rhs c))) := by
  have e := (mapTwo (paramCourse Ledger.Physical.step) (Proof.conjLeft old).symmEq (.refl s)).eqTrans ok
  rw [← Ledger.Physical.inst]
  exact (Inputs.Test.correct _ Ledger.Physical.free).take
    ((Ledger.Physical.equation _ _ _ _ _ _ _).symmEq.eqTrans e)

def finish (tree : Proof Δ (Parametric.valid op N p s log y f x c))
    (phys : Proof Δ (Ledger.Physical.ok s
      (TreeScan.node (Cert.header f x y (Cert.pointer c)) (TreeScan.lhs c) (TreeScan.rhs c))))
    (book : Proof Δ (TreeCheck.ok labels s
      (TreeScan.node (Cert.header f x y (Cert.pointer c)) (TreeScan.lhs c) (TreeScan.rhs c)))) :
    Proof Δ (guards labels s c) :=
  .conjIntro ((mapTwo (paramCourse Ledger.Physical.step) (.conjLeft tree) (.refl s)).eqTrans phys)
    ((mapTwo (paramCourse TreeCheck.step) (.conjLeft tree) (.refl (pair labels s))).eqTrans book)

def atom {j : Nat} (low : j+1 < 9) (one : j+1 ≠ 1) (three : j+1 ≠ 3)
    (four : j+1 ≠ 4) (five : j+1 ≠ 5) :
    Lift Δ op N p s log labels (tagTerm (j+1) g) := by
  intro y v f x c d phys rel old tree ok
  have eq := Cert.Vault.Dynamic.reveal (j := j) ((Restore.tagEq rel).symmEq.eqTrans (headEq _ _))
  have dst := Parametric.relabel (.refl _) eq (.refl _) tree
  have data := Restore.recode eq (.refl _) rel
  have h := Ledger.Physical.transfer phys (.conjLeft (.conjRight (.conjRight data))) (.conjLeft (read old ok))
  refine finish dst (Ledger.Physical.make _ _ ?_) (TreeCheck.make _ _ ?_)
  · exact .conjIntro h (.conjIntro (inactive (by omega))
      (.conjIntro (inactive (by omega)) (inactive (by omega))))
  · exact .conjIntro (TreeCheck.other (by omega) one three four five) (.conjIntro (inactive (by omega))
      (.conjIntro (inactive (by omega)) (inactive (by omega))))

end Head

end Selected

end Source

end Edges

end Active

end Labels

end Controller

end Schedule

end SourceLog

end Decode

end Dispatch

end Fresh
end Shelf
end Nested

end TableCopy
end OrdinaryCall
end Birth
end Opening
end Physical
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
