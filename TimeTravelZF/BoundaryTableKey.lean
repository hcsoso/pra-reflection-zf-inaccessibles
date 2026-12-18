import TimeTravelZF.BoundaryTableSiteProof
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

def callAtWidth (x H : Term n) :=
  let key := Term.unary .succ x
  let mark := Term.unary .succ key
  askTrip key mark mark key H

def computedCall (pc l log w xs ctx ann kids : Term n)
    (now : Proof Δ (current k (compile k driver) g i))
    (tick : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (ok : Proof Δ (Ordinary.entry (here k driver g i).board h))
    (baseEq : Proof Δ (.eq (width k (here k driver g i).board) x))
    (cost : Proof Δ (.eq (Denials.rank f) H)) :
    Proof Δ (.eq (.unary returnCode (Control.cutPacket k driver g i pc f l log w xs ctx ann kids))
      (callAtWidth x H)) := by
  let N := (header g).budget
  let mid := here k driver g (.unary .succ i)
  let b := debit mid.board
  let tag := Control.cutPacket k driver g i pc f l log w xs ctx ann kids
  have key := (progressWidth now tick ok).eqTrans (mapOne .succ baseEq)
  have mark := (widthAfter (Δ := Δ) k N mid.log b (Series.flag 0) .zero .one
    (.binary (Machine.upperEdges k) b .zero)).eqTrans (mapOne .succ key)
  have note : Proof Δ (.eq (noteAt tag) (newNote k driver g i pc l w xs)) := pairFields.left _ _
  have ref : Proof Δ (.eq (refAt tag) (reference log f ctx ann kids)) :=
    leftField (pairFields.right _ _)
  have source := (mapOne .leftCode (mapOne .rightCode ref)).eqTrans
    (OrdinaryCall.sourceEq log f ctx ann kids)
  have first := (leftField note).eqTrans key
  have second := (leftField (rightField note)).eqTrans mark
  have anchor := (leftField (rightField (rightField note))).eqTrans key
  exact (returnEq tag).eqTrans (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode ((mapOne gradeCode source).eqTrans cost)
      (mapTwo .pairCode first (mapTwo .pairCode second (mapTwo .pairCode second anchor)))))

def afterCutWidth (x : Term n) := Term.unary .succ (two x)

def cutWidth (now : Proof Δ (current k (compile k driver) g i))
    (tick : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (ok : Proof Δ (Ordinary.entry (here k driver g i).board h))
    (step : Proof Δ (ChoiceBatch.switched k driver g (.unary .succ i) .zero)) :
    Proof Δ (.eq (width k (here k driver g (two i)).board)
      (afterCutWidth (width k (here k driver g i).board))) := by
  let mid := here k driver g (.unary .succ i)
  let N := (header g).budget
  let b := debit mid.board
  let u := Series.body k N mid.log b .zero 1
  have first := (widthAfter (Δ := Δ) k N mid.log b (Series.flag 0) .zero .one
    (.binary (Machine.upperEdges k) b .zero)).eqTrans (mapOne .succ (progressWidth now tick ok))
  have out := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight step)))
  exact (mapOne (Machine.width k) out).eqTrans
    ((widthAfter k N (Series.logAt k N mid.log b .zero 1) u (Series.flag 1) .zero .one
      (.binary (Machine.upperEdges k) u .zero)).eqTrans (mapOne .succ first))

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
