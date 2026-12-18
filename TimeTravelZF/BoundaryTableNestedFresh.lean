import TimeTravelZF.BoundaryTableNestedFixedDriver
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
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

namespace Fresh
open Lowering

/-- Preserve the original fuel as a separate bound on subtree demand. -/
def covered (k : Nat) (p x : Term n) :=
  Internal.lower (.unary (SourceBudget.fuel k) p) (demand x)

def start (k : Nat) (p : Term n) : Proof Δ (covered k p (SourceBudget.tree k p)) :=
  replaceBound (SourceBudget.fuelEq k p).symmEq (.refl _)
    (Ordinary.grade (Travel.Funding.depth (SourceBudget.tree k p)) (demand (SourceBudget.tree k p)))

def spare (k : Nat) (p : Term n)
    (bound : Proof Δ (Internal.lower (.unary (SourceBudget.fuel k) p) x)) :
    Proof Δ (Internal.lower (header (SourceBudget.input k p)).budget (.unary .succ x)) := by
  have root := readRoot (Δ := Δ) k (.unary (SourceBudget.fuel k) p) p
  exact replaceBound root.budget.symmEq (.refl _) (withinNext (withinNext (incBound bound)))

def unary (old : Proof Δ (covered k p (Stock.cellTerm .one u g l .zero))) :
    Proof Δ (covered k p l) :=
  .conjRight (SourceBudget.unaryBounds (.refl _) old)

def split (old : Proof Δ (covered k p (Stock.cellTerm (.numeral 2) u g l R))) :
    Proof Δ (.conj (covered k p l) (covered k p R)) := by
  have total := replaceBound (.refl _) (Travel.Funding.splitDemand _ _ _ _) old
  have both := maxBounds (Δ := Δ) (demand l) (demand R)
  exact .conjIntro (extendBound total (.conjLeft both)) (extendBound total (.conjRight both))

def cut (old : Proof Δ (covered k p (cutCell F ctx l R))) :
    Proof Δ (.conj (Internal.lower (header (SourceBudget.input k p)).budget (.unary .succ (required F)))
      (.conj (covered k p l) (covered k p R))) := by
  have parts := SourceBudget.cutBounds (.refl _) old
  have kids := Proof.conjRight parts
  exact .conjIntro (spare k p (.conjLeft parts))
    (.conjIntro (.conjRight (.conjLeft kids)) (.conjRight (.conjRight kids)))

def tower (k : Nat) (p : Term n) :
    Proof Δ (Internal.lower (header (SourceBudget.input (k+1) p)).budget
      (.unary .succ (required (Theory.Compile.asserted k)))) :=
  spare (k+1) p (.conjLeft (SourceBudget.towerBounds k p (start (k+1) p)))

def referenceBound (log t F ctx ann kids : Term n) :
    Proof Δ (Internal.lower (size (append log t (reference log F ctx ann kids)))
      (.unary .succ (Links.number (reference log F ctx ann kids)))) := by
  have idx : Proof Δ (.eq (Links.number (reference log F ctx ann kids)) (size log)) :=
    pairFields.left _ _
  exact replaceBound (Travel.Birth.length _ _).symmEq (mapOne .succ idx.symmEq) (withinSelf _)

def pointerAt (k : Nat) (driver : Program 3) (g i pc F l log w xs ctx ann kids : Term n) :=
  let N := (header g).budget
  let mid := here k driver g (.unary .succ i)
  let b := debit mid.board
  let x := Series.handle k N mid.log b .zero 0
  let z := Series.handle k N mid.log b .zero 1
  let t := newNote k driver g i pc l w xs
  record (packet t (reference log F ctx ann kids) (Env.obj w))
    (Series.body k N mid.log b .zero 1) .zero
    (time k N mid.log b .zero 0) (time k N mid.log b .zero 1) N (indices x) (indices z)

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (proofValue)

def certAt (k : Nat) (driver : Program 3) (g i pc F l log w xs ctx ann kids : Term n) :=
  TreeScan.node (Cert.header (Exit.neg F) (proofValue k driver g i pc l w xs) w
    (pointerAt k driver g i pc F l log w xs ctx ann kids)) .zero .zero

def born (call : Proof Δ (newCall k driver g i table pc F l log w xs ctx ann kids))
    (fit : Proof Δ (ObjectWalk.DiagonalRead.accepts (size (Env.obj w)) F))
    (credit : Proof Δ (Internal.lower (header g).budget (.unary .succ (required F)))) :
    let dst := here k driver g (.unary .succ (.unary .succ i))
    let next := extendedLog k driver g i pc F l log w xs ctx ann kids
    Proof Δ (archived k (header g).budget table dst.log dst.board next (size next) w (Exit.neg F)
      (proofValue k driver g i pc l w xs) (certAt k driver g i pc F l log w xs ctx ann kids)) := by
  have data := ByTable.ordinary (Proof.conjLeft call)
  have reg := Proof.conjRight call
  have src := sourceEq (Δ := Δ) log F ctx ann kids
  have pay := replaceBound (.refl _) (mapOne .succ (mapOne .succ (mapOne gradeCode src.symmEq))) credit
  exact Nested.leaf (ByTable.atBirth data fit) (.conjIntro (referenceBound _ _ _ _ _ _)
    (.conjIntro (Saved.nextTime _ _ _ _ _ 0)
      (.conjIntro (.conjLeft reg) (.conjIntro (freePin _ (.conjRight reg)) pay))))

def rightState (k : Nat) (driver : Program 3) (g i table pc F l log w xs ctx ann kids cs : Term n) :=
  let next := extendedLog k driver g i pc F l log w xs ctx ann kids
  active k driver g (.unary .succ (.unary .succ i)) table next (size next) w
    (TreeScan.push (Exit.neg F) ctx) (TreeScan.push (proofValue k driver g i pc l w xs) xs)
    (TreeScan.push (certAt k driver g i pc F l log w xs ctx ann kids) cs)

def right (call : Proof Δ (newCall k driver (SourceBudget.input k p) i table pc F l log w xs ctx ann kids))
    (fit : Proof Δ (ObjectWalk.DiagonalRead.accepts (size (Env.obj w)) F))
    (old : Proof Δ (covered k p (cutCell F ctx l R)))
    (tail : Proof Δ (active k driver (SourceBudget.input k p) (.unary .succ (.unary .succ i))
      table log (size log) w ctx xs cs)) :
    Proof Δ (rightState k driver (SourceBudget.input k p) i table pc F l log w xs ctx ann kids cs) := by
  let t := newNote k driver (SourceBudget.input k p) i pc l w xs
  let target := Links.target t (reference log F ctx ann kids)
  have le := replaceBound (Travel.Birth.length (Δ := Δ) log target).symmEq (.refl _)
    (withinNext (withinSelf _))
  exact insert (increase le (extendLog target tail)) (born call fit (.conjLeft (cut old)))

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
