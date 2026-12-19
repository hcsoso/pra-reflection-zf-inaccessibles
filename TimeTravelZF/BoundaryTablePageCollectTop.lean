import TimeTravelZF.BoundaryTablePageCollect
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

namespace Pages
variable {src₀ : Row n}

open Travel (size)
namespace Collect
variable {dst₀ : Row n}

open History.Insertion (base middle firstLog secondLog)

def aboveDomain (N p : Term n) (hx : Proof Δ (inBoard k b x))
    (hi : Proof Δ (Internal.lower (level k b o) (level k b x))) :
    let a := level k b o
    Proof Δ (mem (down (History.Insertion.board k N p b o a)) (pair x (.unary .succ (width k b)))) := by
  let a := level k b o
  let u := History.Insertion.base k N p b o
  let v := History.Insertion.middle k N p b o
  have size₁ := History.Insertion.middleEq (Δ := Δ) k N p b o
  have size₂ := History.Insertion.lastEq (Δ := Δ) k N p b o a
  have old : Proof Δ (inBoard k u x) := replaceBound size₁.symmEq (.refl _) (withinNext hx)
  have keep : Proof Δ (.eq (level k u x) (level k b x)) :=
    Frame.levelOfPrefix hx (fun hit => Frame.birthSlot N p .zero a .zero _ hit)
  have edge := roofAbove N (firstLog p b) .one old (replaceBound (.refl _) keep.symmEq hi)
  have final := Permanent.preserve N (secondLog k N p b o) .one a .one
    (.binary (Machine.upperEdges k) (History.Insertion.firstRoof k N p b o a) a)
    (replaceBound size₂.symmEq (.refl _) (withinNext old))
    (replaceBound size₂.symmEq (.refl _) (withinSelf (.unary .succ v))) edge
  exact (mapTwo Lists.member (.refl _) (mapTwo .pairCode (.refl _) size₁.symmEq)).eqTrans final

def extraDomain (step : Proof Δ (matchesRow dst₀ (History.Insertion.issue k cfg src₀ o)))
    (hx : Proof Δ (inBoard k (debit src₀.board) x))
    (hi : Proof Δ (Internal.lower (level k (debit src₀.board) o) (level k (debit src₀.board) x))) :
    let v := width k (debit src₀.board)
    let h := size src₀.log
    let past := firstPage k cfg.budget dst₀
    Proof Δ (Support.Check.extra cfg.budget (Ordinary.bump 2 v) (Ordinary.bump 2 h) x
      (Prefix.Check.body k past)) := by
  let N := cfg.budget
  let b := debit src₀.board
  let v := width k b
  let h := size src₀.log
  let w := debit dst₀.board
  let past := firstPage k N dst₀
  have prep := draw step
  have data := Proof.conjLeft (Proof.conjRight step)
  have wide := (Frame.debitWidth k dst₀.board).eqTrans (Proof.conjLeft (Proof.conjRight prep))
  have pos : Proof Δ (inBoard k w x) :=
    replaceBound wide.symmEq (.refl _) (withinNext (withinNext (withinNext hx)))
  have mid : Proof Δ (inBoard k w (.unary .succ v)) :=
    replaceBound wide.symmEq (.refl _) (withinNext (withinSelf (Ordinary.bump 2 v)))
  have eq : Proof Δ (.eq (parts w) (parts dst₀.board)) :=
    (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
  have edge : Proof Δ (mem (down w) (pair x (.unary .succ v))) :=
    changeMem (mapOne .rightCode eq) (changeMem (mapOne .rightCode
      (mapOne .leftCode (mapOne .rightCode data))) (aboveDomain N src₀.log hx hi))
  have keep := Permanent.preserve N dst₀.log .zero .zero .one
    (.binary (Machine.upperEdges k) w .zero) pos mid edge
  have graph : Proof Δ (.eq (Support.pageBelow (Prefix.Check.body k past)) (down past)) :=
    mapOne .rightCode ((mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _))
  have dot₁ := projected (inSeries N dst₀.log 1 (Proof.conjLeft (Proof.conjRight (Proof.conjLeft prep))))
  have pv := predSucc (Δ := Δ) (.unary .succ v)
  have ph := predSucc (Δ := Δ) (.unary .succ h)
  have point := mapTwo .pairCode (.refl (.one : Term n)) (mapTwo .pairCode ph
    (mapTwo .pairCode (.refl N) (mapOne Lists.indices pv)))
  exact .conjIntro (((mapTwo Lists.lookup (.refl _) pv).eqTrans dot₁).eqTrans (mapOne .succ point.symmEq))
    (.conjIntro (replaceBound pv.symmEq (.refl _) (withinNext hx))
      ((mapTwo Lists.member graph (mapTwo .pairCode (.refl _) pv)).eqTrans keep))

end Collect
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
