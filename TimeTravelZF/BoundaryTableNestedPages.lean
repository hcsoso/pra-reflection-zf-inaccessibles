import TimeTravelZF.BoundaryTableNestedMove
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
variable {dst : Term n}

open Preserve (riseSnapshot riseCurrent risePaid)

def archived (k : Nat) (N table p v log bound y f x c : Term n) :=
  tree k N table p v (snapshot k p v) log bound y f x c

def appendPage (b : Term n) (old : Proof Δ (archived k N table p v log bound y f x c)) :
    Proof Δ (archived k N table (savedPage p b) v log bound y f x c) := by
  refine preserve ?_ ?_ ?_ ?_ old
  · rw [riseSaved]
    exact fun h => h.appendPage _
  · rw [riseSnapshot,riseSnapshot,riseSaved]
    exact Saved.appendLink _ _ _ _ _
  all_goals simp only [riseSnapshot,riseSaved]; exact Saved.unchanged _ _ _ _

theorem risePaste (k : Nat) (v b a d pivot j z : Term n) :
    rise (Merge.output k v b (Travel.fields a d pivot j z)) =
      Merge.output k (rise v) (rise b) (Travel.fields (rise a) (rise d) (rise pivot) (rise j) (rise z)) := by
  simp only [Merge.output,Travel.fields,pair,rise,Term.rename_binary,Term.rename_ternary]

def restore (b a d pivot j z : Term n) (old : Proof Δ (archived k N table p v log bound y f x c)) :
    Proof Δ (archived k N table p (Merge.output k v b (Travel.fields a d pivot j z))
      log bound y f x c) := by
  refine preserve ?_ ?_ ?_ ?_ old
  · rw [risePaste]
    exact fun h => h.stayLeft _ _
  · simp only [riseSnapshot,risePaste]
    exact Saved.restoreLink _ _ _ _ _ _ _ _ _ _
  all_goals simp only [riseSnapshot,risePaste]; exact Saved.directed _ _ _ _ _ _ _ _ _

def pay (old : Proof Δ (archived k N table p v log bound y f x c)) :
    Proof Δ (tree k N table p (debit v) (Preserve.paid k p v) log bound y f x c) := by
  refine preserve ?_ ?_ ?_ ?_ old
  · simp only [rise,debit,chargedBody,Target.body,parts,companions,charge,Command.pointer,controls,
      pair,Target.pair,fst,snd,Term.rename_binary,Term.rename_unary]
    exact fun h => h.pay
  · rw [riseSnapshot,risePaid]
    exact Preserve.debitLink _ _ _ _
  all_goals simp only [riseSnapshot,risePaid]; exact Preserve.debitDirected _ _ _

def draw (d a flag e : Term n) (old : Proof Δ (archived k N table p v log bound y f x c)) :
    Proof Δ (tree k N table (savedPage p v) (afterBirth k N p v d (tag a flag e))
      (Preserve.current k N p v d a flag e) log bound y f x c) := by
  refine preserve ?_ ?_ ?_ ?_ old
  · rw [riseSaved]
    simp only [rise,afterBirth,enlarged,Permanent.glue,arrows,tag,pair,fst,
      Term.rename_ternary,Term.rename_binary,Term.rename_unary]
    exact fun h => h.add _ _ _ _
  · rw [riseSnapshot,riseCurrent]
    exact Preserve.keepLive _ _ _ _ _ _ _ _ _
  all_goals simp only [riseSnapshot,riseCurrent]; exact Preserve.directed _ _ _ _ _ _ _ _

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
