import TimeTravelZF.BoundaryTableCheckedLaw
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

open Travel (size)
open History.Insertion (base firstRoof middle last firstLog secondLog)
namespace Pages

def dotAt (k : Nat) (b N a v h f : Term n) :=
  Return.ordinary k b v (dot a f h N (indices v))

def normalize (pos : Proof Δ (.eq x v)) (clock : Proof Δ (.eq (size p) h))
    (hit : Proof Δ (Return.ordinary k b x (Permanent.record N p x a f))) :
    Proof Δ (dotAt k b N a v h f) := by
  have data := mapTwo .pairCode (.refl a) (mapTwo .pairCode (.refl f)
    (mapTwo .pairCode clock (mapTwo .pairCode (.refl N) (mapOne Lists.indices pos))))
  exact (mapTwo (Machine.ordinary k) (.refl b) pos.symmEq).eqTrans (hit.eqTrans (mapOne .succ data))

def projected (hit : Proof Δ (dotAt k b N a v h f)) :
    Proof Δ (Travel.slot (fst (Prefix.Check.body k b)) v (Support.point N v h f)) := by
  have hx := Paste.boundOf hit
  have value := (Prefix.Check.readerEq (Δ := Δ) k v b).eqTrans
    ((Projection.hasDot hit).eqTrans (pairFields.right _ _))
  exact (mapTwo Lists.lookup (pairFields.left _ _) (.refl _)).eqTrans
    ((Travel.mappedSlot (Prefix.Check.reader k) b (Travel.Agreement.rangeSlot hx)).eqTrans
      (mapOne .succ value))

def trio (k : Nat) (b N a v h : Term n) :=
  Formula.conj (dotAt k b N a v h .zero)
    (.conj (dotAt k b N a (.unary .succ v) (.unary .succ h) .one)
      (dotAt k b N a (Ordinary.bump 2 v) (Ordinary.bump 2 h) .one))

def onBoard (eq : Proof Δ (.eq t b)) (ok : Proof Δ (dotAt k b N a v h f)) :
    Proof Δ (dotAt k t N a v h f) :=
  (mapTwo (Machine.ordinary k) eq (.refl _)).eqTrans ok

def changeBoard (eq : Proof Δ (.eq t b)) (ok : Proof Δ (trio k b N a v h)) :
    Proof Δ (trio k t N a v h) :=
  .conjIntro (onBoard eq (.conjLeft ok))
    (.conjIntro (onBoard eq (.conjLeft (.conjRight ok))) (onBoard eq (.conjRight (.conjRight ok))))

def firstTwo (k : Nat) (N p b x : Term n) :
    let a := level k b x
    let past := firstRoof k N p b x a
    let v := width k b
    let h := size p
    Proof Δ (.conj (dotAt k past N a v h .zero)
      (dotAt k past N a (.unary .succ v) (.unary .succ h) .one)) :=
  .conjIntro (Return.old _ _ _ _ _ _ (History.Insertion.insertHit k N p b x))
    (normalize (History.Insertion.middleEq k N p b x) (Target.appendSize p b)
      (History.Insertion.middleHit k N p b x _))

def allThree (k : Nat) (N p b x : Term n) :
    let a := level k b x
    Proof Δ (trio k (History.Insertion.board k N p b x a) N a (width k b) (size p)) := by
  let a := level k b x
  have head := firstTwo (Δ := Δ) k N p b x
  have pos := (History.Insertion.lastEq (Δ := Δ) k N p b x a).eqTrans
    (mapOne .succ (History.Insertion.middleEq k N p b x))
  have stamp := (Target.appendSize (Δ := Δ) (firstLog p b) (History.Insertion.base k N p b x)).eqTrans
    (mapOne .succ (Target.appendSize p b))
  exact .conjIntro (Return.old _ _ _ _ _ _ (.conjLeft head))
    (.conjIntro (Return.old _ _ _ _ _ _ (.conjRight head))
      (normalize pos stamp (History.Insertion.endHit k N p b x a)))
end Pages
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
