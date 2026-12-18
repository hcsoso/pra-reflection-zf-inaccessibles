import TimeTravelZF.BoundaryTableNestedFire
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

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Restore
open ObjectWalk
open Ledger.Floyd (boardClosed)
open Track.Batch (changeRight)
open Cert.Vault.Correspondence (agreement)

def chainRule (f h s x w y : Term n) :
    Triple.Rule (ObjectWalk.world f s x y) (ObjectWalk.world h s w y)
      (ObjectWalk.world f s x y) (ObjectWalk.world h s w y)
      (ObjectWalk.world f s x w) (boardClosed s) where
  apply := by
    intro Γ r p i j l closed dep A B _ _
    have e := Triple.sameDepth _ _ _ _ _ _ _ _ dep
    exact (Joint.context _ _ _ _ r).give (Ledger.Seal.LeftPlan.composeSlot closed
      ((Joint.context f s x y r).take A)
      (ObjectWalk.changeContext (.refl _) e.symmEq (.refl _) (.refl _)
        ((Joint.context h s w y p).take B)))

theorem riseClosure (s : Term n) : (boardClosed s).weaken = boardClosed (rise s) := by
  simp only [boardClosed,Ledger.Floyd.closed,Ledger.Floyd.valid,Inputs.passes,bad,
    Travel.Birth.count,Travel.Birth.below,Travel.Birth.diagram,Travel.graph,dots,size,
    pair,fst,snd,rise,Formula.weaken,Formula.rename,Term.rename_zero,Term.rename_binary,Term.rename_unary]

def compose (closed : Proof Δ (boardClosed s))
    (A : Proof Δ (Joint.valid f g s x y)) (B : Proof Δ (Joint.valid h g s w y)) :
    Proof Δ (Joint.valid f h s x w) := by
  have L := Proof.conjLeft A
  have R := Proof.conjLeft B
  refine .conjIntro ?_ (Triple.combineScope (.conjRight A) (.conjRight B))
  refine Triple.applyWith closed ?_ (Triple.root L R L R)
  simp only [Joint.riseWorld,riseClosure]
  exact chainRule _ _ _ _ _ _

def restoreRows (closed : Proof Δ (boardClosed s))
    (rows : Proof Δ (Rows.done s w w m)) (old : Proof Δ (Joint.valid f g s m y)) :
    Proof Δ (Joint.valid f g s w y) := by
  have scope := Triple.combineScope (Proof.conjRight old) (Proof.conjRight old)
  have len := (Proof.conjLeft (Proof.conjRight rows)).symmEq
  have mask : Proof Δ (.eq (Joint.mask w) (Joint.mask m)) :=
    (DiagonalRead.canonical _).eqTrans ((mapTwo (walk DiagonalRead.mark) len (.refl _)).eqTrans
      (DiagonalRead.canonical _).symmEq)
  have same := DiagonalRead.recover rows (Pass.bindings mask (.refl _) scope)
  exact compose closed same (Reverse.flipValid old)

end Restore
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
