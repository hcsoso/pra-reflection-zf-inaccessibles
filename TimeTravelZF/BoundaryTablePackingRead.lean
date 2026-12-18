import TimeTravelZF.BoundaryTablePackingShadow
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

open Cert.Vault
variable {φ : Aux.F}

def targetEq (log f a b j A B u v pc l w ctx xs ann kids : Term n) :
    Proof Δ (.eq (Links.target (Annotation.encode a b j A B u v pc l w xs)
      (reference log f ctx ann kids))
      (Mixed.item (size log) f j v pc l w u ctx xs ann kids)) := by
  have e0 := Proof.refl (Δ := Δ) (reference log f ctx ann kids)
  have e1 := Annotation.tail e0
  have e2 := Annotation.tail e1
  have e3 := Annotation.tail e2
  have data := mapTwo .pairCode (.refl u)
    (mapTwo .pairCode (Annotation.head e2) (mapTwo .pairCode (.refl xs) (Annotation.head e3)))
  exact (Links.encoded _ _ _ _ _ _ _ _ _ _ _ _).eqTrans (mapTwo .pairCode (Annotation.head e0)
    (mapTwo .pairCode (Annotation.head e1)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode data (Annotation.tail e3)))))

def lookup (log f a b j A B u v pc l w ctx xs ann kids : Term n) :
    let y := Mixed.item (size log) f j v pc l w u ctx xs ann kids
    let out := snoc log y
    Proof Δ (pointsTo out (size out) f (Annotation.encode a b j A B u v pc l w xs)
      (reference log f ctx ann kids)) := by
  let r := reference log f ctx ann kids
  let y := Mixed.item (size log) f j v pc l w u ctx xs ann kids
  have key : Proof Δ (.eq (Links.number r) (size log)) := pairFields.left _ _
  have hit := (mapTwo Lists.lookup (.refl (snoc log y)) key).eqTrans (Travel.Birth.last log y)
  have lt := replaceBound (Travel.Birth.length log y).symmEq (mapOne .succ key.symmEq)
    (withinSelf (.unary .succ (size log)))
  exact .conjIntro lt (.conjIntro (hit.eqTrans (mapOne .succ
    (targetEq log f a b j A B u v pc l w ctx xs ann kids).symmEq))
    (Links.formulaEq (sourceEq _ _ _ _ _).symmEq))

def ready (k : Nat) (N p table log ledger book dir vault shelf f a b j A B u v pc l w ctx xs ann kids slots deps zs h : Term n) :=
  let out := snoc log (Mixed.item (size log) f j v pc l w u ctx xs ann kids)
  let next := snoc ledger (Ledger.entry u ctx xs ann)
  let t := Annotation.encode a b j A B u v pc l w xs
  let r := reference log f ctx ann kids
  Formula.conj (state k N p table out next book (snoc dir slots) (snoc vault deps) (snoc shelf zs))
    (.conj (pointsTo out (size out) f t r)
      (.imp (mem ctx (Exit.neg h))
        (child k N p table out next book (snoc dir slots) (snoc vault deps) (snoc shelf zs) t r h)))

def finishAndRead (a b A B h : Term n) (old : Proof Δ (collecting k N p table log
      (Mixed.item (size log) f j v pc l w u ctx xs ann kids) ledger book dir vault shelf w
        ctx xs ann kids slots deps zs)) :
    Proof Δ (ready k N p table log ledger book dir vault shelf f a b j A B u v pc l w ctx xs ann kids slots deps zs h) := by
  have out := commitRows old
  have hit := lookup (Δ := Δ) log f a b j A B u v pc l w ctx xs ann kids
  let P := mem ctx (Exit.neg h)
  have ask : Proof (P :: Δ) P := .logical (.premise .zero)
  have e := Annotation.head (Annotation.tail (Annotation.tail
    (Proof.refl (Δ := P :: Δ) (reference log f ctx ann kids))))
  exact .conjIntro out (.conjIntro hit (.impIntro (selectChild (PRA.under P out) (PRA.under P hit)
    ((mapTwo Lists.member e (.refl _)).eqTrans ask))))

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
