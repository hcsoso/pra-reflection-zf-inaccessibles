import TimeTravelZF.BoundaryTableNestedFresh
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
variable {shelf : Term n}
open Lowering

def indexAt (t r : Term n) :
    Proof Δ (.eq (Saved.index (Links.target t r)) (.unary .succ (Travel.stamp (Annotation.pivot t)))) := by
  have eq := Proof.refl (Δ := Δ) (Links.target t r)
  have site := leftField (rightField (rightField eq))
  have pivot := leftField (rightField site)
  exact mapOne .succ (mapOne .leftCode (mapOne .rightCode pivot))

def save (call : Proof Δ (newCall k driver g i table pc F l log w xs ctx ann kids))
    (store : Proof Δ (Store.holds k (header g).budget table
      (here k driver g (.unary .succ (.unary .succ i))).log log shelf))
    (pastRows : Proof Δ (valid k (header g).budget table
      (here k driver g (.unary .succ (.unary .succ i))).log
      (ChoiceBatch.savedAt k driver g (.unary .succ i) .zero) log (size log) w ctx xs cs)) :
    Proof Δ (Store.holds k (header g).budget table (here k driver g (.unary .succ (.unary .succ i))).log
      (extendedLog k driver g i pc F l log w xs ctx ann kids) (Travel.snoc shelf cs)) := by
  let t := newNote k driver g i pc l w xs
  let r := reference log F ctx ann kids
  let mid := here k driver g (.unary .succ i)
  let N := (header g).budget
  let b := debit mid.board
  have link := ChoiceBatch.unpack (Proof.conjLeft (Proof.conjRight call))
  have noteEq := Proof.refl (Δ := Δ) t
  have pivot := Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail noteEq)))))
  have stamp := (mapOne .leftCode (mapOne .rightCode (Annotation.head pivot))).eqTrans
    (timeEq _ _ _)
  have pos := (indexAt (Δ := Δ) t r).eqTrans ((mapOne .succ stamp).eqTrans
    (Saved.nextTime k N mid.log b .zero 0).symmEq)
  have slot := (mapTwo Lists.lookup (.refl _) pos).eqTrans link.past
  have fields := Annotation.tail (Annotation.tail (Annotation.tail pivot))
  have ref := Annotation.head (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) r)))
  exact Store.appendTarget store (Grid.inside slot)
    (Store.retag (Annotation.head fields) ref (Annotation.tail fields) (.refl _)
      (Store.changeBoard (Inputs.value slot) pastRows))

def moveRows (pages : Proof Δ (.eq P p)) (board : Proof Δ (.eq V b))
    (old : Proof Δ (valid k N table p b log bound w ctx xs cs)) :
    Proof Δ (valid k N table P V log bound w ctx xs cs) :=
  rows old (fun ok => Nested.change (PRA.under _ pages) (PRA.under _ board) ok)

def retained (k : Nat) (driver : Program 3) (g i table log w ctx xs cs shelf : Term n) :=
  let dst := here k driver g (.unary .succ i)
  let N := (header g).budget
  Formula.conj (Store.holds k N table dst.log log shelf)
    (.conj (valid k N table dst.log (ChoiceBatch.savedAt k driver g i .zero)
        log (size log) w ctx xs cs)
      (valid k N table dst.log dst.board log (size log) w ctx xs cs))

def paired (step : Proof Δ (ChoiceBatch.switched k driver g i .zero))
    (old : Proof Δ (active k driver g i table log (size log) w ctx xs cs))
    (store : Proof Δ (Store.holds k (header g).budget table (here k driver g i).log log shelf)) :
    Proof Δ (retained k driver g i table log w ctx xs cs shelf) := by
  let src := here k driver g i
  let N := (header g).budget
  let b := debit src.board
  let u := Series.body k N src.log b .zero 1
  have eq := Proof.conjRight (Proof.conjRight (Proof.conjRight step))
  have pastRows : Proof Δ (valid k N table (Series.logAt k N src.log b .zero 1) u
      log (size log) w ctx xs cs) :=
    rows old (fun ok => Right.repeatDraw .zero 1 (Nested.pay ok))
  have currentRows : Proof Δ (valid k N table (Series.logAt k N src.log b .zero 2)
      (Series.body k N src.log b .zero 2) log (size log) w ctx xs cs) :=
    rows old (fun ok => Right.repeatDraw .zero 2 (Nested.pay ok))
  exact .conjIntro (Store.relocate (.conjLeft eq) (Store.growArchive u (Store.growArchive b store)))
    (.conjIntro (moveRows (.conjLeft eq) (.refl _) (page u pastRows))
      (moveRows (.conjLeft eq) (.conjRight eq) currentRows))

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
