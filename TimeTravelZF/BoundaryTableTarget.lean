import TimeTravelZF.BoundaryTableReturn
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

namespace Saved
open Track.Batch (Directed)
open Prefix.Check (project)
variable {Y Z : Term n}

namespace Dependencies
variable {book row : Term n}
open Travel (size)

variable {T : Term n}
open Track.Batch (packet)

namespace Scope
variable {ledger : Term n}
open Exit (neg)

namespace Coverage
variable {slots : Term n}
open Annotation (consEq)

namespace Directory
variable {dir orig ident : Term n}
open Links.History (item)

namespace Stage

namespace Mobile
variable {pool bound : Term n}

namespace RoofStep

variable {α υ : Nat} {child : Aux.Tree} {bs : List Bool} {env : Term n}
open Command (witnessSite higherBody)

open Positive.FirstCut (continueAt)
variable {cursorCode objectsCode : Program 3}

open Prefix.Check (paged)
open Ledger.Seal

open Regularity
open Ledger.Facts (pt)
variable {α₀ υ₀ : Nat}

open Paste.Route
open ObjectWalk (pairElim)

namespace Higher
open Aux.Boundary (higher localRoofs withHigher)

namespace Direct
open ByTable (checks)

def programFields (e : Proof Δ (.eq H (Travel.cat log a)))
    (idx : Proof Δ (.eq (Links.number R) (Links.number r)))
    (old : Proof Δ (pointsTo log (size log) f t r))
    (now : Proof Δ (pointsTo H (size H) F T R)) :
    Proof Δ (.conj (.eq (counter T) (counter t))
      (.conj (.eq (Annotation.left T) (Annotation.left t))
        (.eq (Annotation.deps T) (Annotation.deps t)))) := by
  have retained := Travel.Birth.old a (Proof.conjLeft (.conjRight old))
  have pre := Inputs.value ((mapTwo Lists.lookup e idx).eqTrans retained)
  have cur := Inputs.value (Proof.conjLeft (.conjRight now))
  have before := rightField (rightField (leftField (rightField (rightField pre))))
  have after := rightField (rightField (leftField (rightField (rightField cur))))
  have left := leftField (rightField after)
  have past := leftField (rightField before)
  have src := leftField (rightField (rightField (rightField pre)))
  have dst := leftField (rightField (rightField (rightField cur)))
  exact .conjIntro ((leftField after).symmEq.eqTrans (leftField before))
    (.conjIntro (left.symmEq.eqTrans past)
      ((leftField (rightField (rightField dst))).symmEq.eqTrans
        (leftField (rightField (rightField src)))))

def pointsBack (e : Proof Δ (.eq H (Travel.cat
      (extendedLog k driver g i pc F l log w xs ctx ann kids) a)))
    (idx : Proof Δ (.eq (Links.number r) (size log)))
    (src : Proof Δ (newCall k driver g i table pc F l log w xs ctx ann kids))
    (now : Proof Δ (armed k driver g j table H F x t r W m u b A B c C D)) :
    Proof Δ (.conj (.eq (counter t) pc)
      (.conj (.eq (Annotation.left t) l) (.eq (Annotation.deps t) xs))) := by
  have loc : Proof Δ (.eq (Links.number (reference log F ctx ann kids)) (size log)) :=
    pairFields.left _ _
  have fields := programFields e (idx.eqTrans loc.symmEq)
    (.conjLeft (.conjRight (.conjLeft src))) (.conjLeft (.conjRight (.conjLeft now)))
  have e0 := Proof.refl (Δ := Δ) (newNote k driver g i pc l w xs)
  have e3 := Annotation.tail (Annotation.tail (Annotation.tail e0))
  have e6 := Annotation.tail (Annotation.tail (Annotation.tail e3))
  have e7 := Annotation.tail e6
  have e8 := Annotation.tail e7
  exact .conjIntro ((Proof.conjLeft fields).eqTrans (Annotation.head e7))
    (.conjIntro ((Proof.conjLeft (.conjRight fields)).eqTrans (Annotation.head e8))
      ((Proof.conjRight (.conjRight fields)).eqTrans (Annotation.tail (Annotation.tail e8))))
end Direct
end Higher
end RoofStep
end Mobile
end Stage
end Directory
end Coverage
end Scope
end Dependencies
end Saved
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
