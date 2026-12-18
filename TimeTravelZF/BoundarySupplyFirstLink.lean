import TimeTravelZF.BoundarySupplyFirstAdvance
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

namespace Positive
open Theory.Compile Aux.Boundary
variable {body : Term n}

namespace FirstCut

def skipped (k : Nat) :
    Proof Δ (Formula.eq (matrix k) (neg (asserted k))).neg := by
  apply Proof.impIntro
  exact .impElim (PRA.under _ (positiveMatrix k))
    ((Ledger.headEqOf assumeEq).eqTrans (headEq _ _))

def pickSecond (k : Nat) (x y xs : Term n) :
    Proof Δ (.eq (Inputs.pick (context k) (TreeScan.push x (TreeScan.push y xs)) (neg (asserted k))) y) :=
  Inputs.value (Exit.older x (skipped k) (Exit.newest _ _ _ _))

def entryRef (k : Nat) (log t r : Term n) :=
  reference log (formula k) (context k) (TreeScan.push .zero (TreeScan.push t single))
    (TreeScan.push .zero (TreeScan.push r single))

def found (k : Nat) (log t r x deps body : Term n)
    (eq : Proof Δ (.eq (Annotation.deps T) (TreeScan.push body (TreeScan.push x deps)))) :
    let R := entryRef k log t r
    Proof Δ (.conj (mem (Links.context R) (neg (asserted k)))
      (.conj (.eq (childValue T R (asserted k)) x)
      (.conj (.eq (childNote R (asserted k)) t) (.eq (childRef R (asserted k)) r)))) := by
  let R := entryRef k log t r
  have data := Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) R))
  have ctx := Annotation.head data
  have rest := Annotation.tail data
  have pos := mapTwo findSlot ctx (Proof.refl (neg (asserted k)))
  have hit := Travel.memTail (Δ := Δ) (matrix k) (Travel.memHead (neg (asserted k)) (Theory.Compile.base k))
  exact .conjIntro ((mapTwo Lists.member ctx (.refl _)).eqTrans hit)
    (.conjIntro ((mapTwo getDefault eq pos).eqTrans (pickSecond _ _ _ _))
      (.conjIntro ((mapTwo getDefault (Annotation.head rest) pos).eqTrans (pickSecond _ _ _ _))
        ((mapTwo getDefault (Annotation.tail rest) pos).eqTrans (pickSecond _ _ _ _))))

def linkedBack (k : Nat) (rest : Program 3) (p body : Term n) :=
  let deps := singleton k body
  let g := SourceBudget.input (k+1) p
  let cfg := header g
  let row := here (k+1) (run rest) g .one
  let u := Prefix.Check.body (k+1) (page (k+1) cfg)
  let j := pivotAt (k+1) cfg
  let v := roof (stampAt (k+1) cfg 2) row.amount row.first
  let w := roof (stampAt (k+1) cfg 3) row.amount row.second
  let pivot := roof (stampAt (k+1) cfg 2) cfg.budget (indices j)
  let note := Annotation.encode row.key row.marker j v w u pivot .zero
    (SourceBudget.leftTree k p) Reindex.emptyFrame deps
  let log := Term.zero (n := n)
  let ctx := Theory.Compile.base k (n := n)
  let ann := single (n := n)
  let kids := single (n := n)
  let ref := reference log (asserted k) ctx ann kids
  let value := Travel.denial row.key row.marker (dest (SourceBudget.leftTree k p) .zero Reindex.emptyFrame) deps
  let log₁ := OrdinaryCall.append log note ref
  let next := Term.unary (n := n) .succ .one
  let data := TreeScan.push body (TreeScan.push value deps)
  let notes₁ := TreeScan.push .zero (TreeScan.push note ann)
  let kids₁ := TreeScan.push .zero (TreeScan.push ref kids)
  let log₂ := extendedLog (k+1) (run rest) g next (address k p) (formula k) (leftTree k) log₁
    (environment k) data (context k) notes₁ kids₁
  let T := newNote (k+1) (run rest) g next (address k p) (leftTree k) (environment k) data
  let R := entryRef k log₁ note ref
  Formula.conj (pointsTo log₂ (Links.number R) (asserted k)
      (childNote R (asserted k)) (childRef R (asserted k)))
    (.conj (.eq (childValue T R (asserted k)) value)
      (.conj (.eq (childNote R (asserted k)) note) (.eq (childRef R (asserted k)) ref)))

def back (rest : Program 3) (body : Term n)
    (ok : Proof Δ (.eq (.unary (Theory.refute (k+1)) p) .one)) :
    Proof Δ (linkedBack k rest p body) := by
  let deps := singleton k body
  let g := SourceBudget.input (k+1) p
  let cfg := header g
  let row := here (k+1) (run rest) g .one
  let u := Prefix.Check.body (k+1) (page (k+1) cfg)
  let j := pivotAt (k+1) cfg
  let v := roof (stampAt (k+1) cfg 2) row.amount row.first
  let w := roof (stampAt (k+1) cfg 3) row.amount row.second
  let pivot := roof (stampAt (k+1) cfg 2) cfg.budget (indices j)
  let note := Annotation.encode row.key row.marker j v w u pivot .zero
    (SourceBudget.leftTree k p) Reindex.emptyFrame deps
  let log := Term.zero (n := n)
  let ctx := Theory.Compile.base k (n := n)
  let ann := single (n := n)
  let kids := single (n := n)
  let ref := reference log (asserted k) ctx ann kids
  let value := Travel.denial row.key row.marker (dest (SourceBudget.leftTree k p) .zero Reindex.emptyFrame) deps
  let log₁ := OrdinaryCall.append log note ref
  let next := Term.unary (n := n) .succ .one
  let data := TreeScan.push body (TreeScan.push value deps)
  let T := newNote (k+1) (run rest) g next (address k p) (leftTree k) (environment k) data
  have eq := found (T := T) (Δ := Δ) k log₁ note ref value deps body (payloadEq _ _ _ _ _ _ _ _ _ _ _)
  have state := Proof.conjLeft (.conjRight (reach rest body ok))
  have hit := points (.conjRight (.conjRight state))
  exact .conjIntro (Scope.request (.conjLeft state) hit (.conjLeft eq)) (.conjRight eq)

end FirstCut
end Positive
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
