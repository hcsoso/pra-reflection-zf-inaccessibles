import TimeTravelZF.BoundaryTablePhysicalLaw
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

namespace PhysicalBook
open Saved
open Saved.Dependencies (datum context fields terms unpair)
open Travel (size)
variable {book row : Term n} {src₀ dst₀ : Row n}

open Saved.Dependencies.Scope
open Saved.Dependencies.Scope.Coverage (indexOf)
variable {ledger dir vault shelf : Term n}

namespace Packing
open Travel (snoc)
variable {slots zs : Term n}

def position (p log y v : Term n) :=
  Formula.conj (Inputs.inRange (snoc log y) (size log))
    (Travel.slot p (Saved.index (Env.get (snoc log y) (size log))) v)

def locate (log f j pc l w u ctx xs ann kids : Term n)
    (page : Proof Δ (Travel.slot p (.unary .succ (Travel.stamp a)) v)) :
    Proof Δ (position p log (Mixed.item (size log) f j a pc l w u ctx xs ann kids) v) := by
  let y := Mixed.item (size log) f j a pc l w u ctx xs ann kids
  have hit := Travel.Birth.last (Δ := Δ) log y
  have e := Inputs.value hit
  have site := Annotation.head (Annotation.tail (Annotation.tail e))
  have pivot := Annotation.head (Annotation.tail site)
  have eq := mapOne .succ (mapOne .leftCode (mapOne .rightCode pivot))
  exact .conjIntro (Grid.inside hit) ((mapTwo Lists.lookup (.refl p) eq).eqTrans page)

def install (slot : Proof Δ (position p log y v))
    (clock : Proof Δ (.eq B (.unary .succ A)))
    (child : Proof Δ (onPage k N p v table log f x t r w m u l A B c C D)) :
    Proof Δ (valid k N p table (snoc log y) (size log) f x t r w m u l A B c C D) := by
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjLeft child))
  have page := Proof.conjRight slot
  exact .conjIntro clock (.conjIntro (.conjIntro (.conjLeft slot) (Grid.inside page))
    (.conjIntro (.conjLeft hit)
      (changeBoard (.refl _) (Inputs.value page) (appendLog y child))))

def link (old : Proof Δ (availableNow log ctx ann kids))
    (hit : Proof Δ (pointsTo log (size log) f t r)) :
    Proof Δ (availableNow log (TreeScan.push (Exit.neg f) ctx)
      (TreeScan.push t ann) (TreeScan.push r kids)) := by
  have same := Links.formulaEq (tailEq (Δ := Δ) (.numeral 8) f)
  have next := Proof.conjIntro (Proof.conjLeft hit) (Proof.conjIntro
    (Proof.conjLeft (Proof.conjRight hit)) (Links.join same (Proof.conjRight (Proof.conjRight hit))))
  exact Inputs.extend old (Links.encode (.impIntro (PRA.under _ next)))

end Packing
end PhysicalBook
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
