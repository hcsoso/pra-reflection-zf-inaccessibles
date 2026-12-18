import TimeTravelZF.BoundaryTablePageDots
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
variable {src₀ dst₀ : Row n}

def archiveAt (k : Nat) (p past N a v h : Term n) :=
  Formula.conj (Travel.slot p (Ordinary.bump 2 h) past)
    (.conj (.eq (width k past) (Ordinary.bump 2 v))
    (.conj (dotAt k past N a v h .zero)
    (.conj (dotAt k past N a (.unary .succ v) (.unary .succ h) .one)
      (Internal.lower (Frame.fuel past) (.numeral 2)))))

def save (k : Nat) (N p b x : Term n) (fuel : Proof Δ (Internal.lower (Frame.fuel b) (.numeral 2))) :
    let a := level k b x
    let past := firstRoof k N p b x a
    Proof Δ (archiveAt k (History.Insertion.log k N p b x a) past N a (width k b) (size p)) := by
  let a := level k b x
  let past := firstRoof k N p b x a
  have pair₀ := firstTwo (Δ := Δ) k N p b x
  have len := (History.Insertion.lastEq (Δ := Δ) k N p b x a).eqTrans
    (mapOne .succ (History.Insertion.middleEq k N p b x))
  have stamp := (Target.appendSize (Δ := Δ) (firstLog p b) (History.Insertion.base k N p b x)).eqTrans
    (mapOne .succ (Target.appendSize p b))
  have ctl : Proof Δ (.eq (controls past) (controls b)) :=
    (controlEq (afterEq _ _ _ _ _ _ _ _)).eqTrans (controlEq (afterEq _ _ _ _ _ _ _ _))
  exact .conjIntro ((mapTwo Lists.lookup (.refl _) stamp.symmEq).eqTrans (Series.pageLast _ _))
    (.conjIntro len (.conjIntro (.conjLeft pair₀) (.conjIntro (.conjRight pair₀)
      (replaceBound (mapOne .leftCode ctl).symmEq (.refl _) fuel))))

def remember (old : Proof Δ (archiveAt k p past N a v h))
    (hit : Proof Δ (Travel.slot S (Ordinary.bump 2 h) past)) :
    Proof Δ (archiveAt k S past N a v h) :=
  .conjIntro hit (.conjRight old)

def memory (k : Nat) (dst : Row n) (past N a v h : Term n) :=
  Formula.conj (archiveAt k dst.log past N a v h) (trio k dst.board N a v h)

def fromDraw (step : Proof Δ (matchesRow dst₀ (History.Insertion.issue k cfg src₀ x)))
    (fuel : Proof Δ (Internal.lower (Frame.fuel src₀.board) (.numeral 3))) :
    let b := debit src₀.board
    let a := level k b x
    let past := firstRoof k cfg.budget src₀.log b x a
    Proof Δ (memory k dst₀ past cfg.budget a (width k b) (size src₀.log)) := by
  let b := debit src₀.board
  let N := cfg.budget
  have ctl := controlEq (Δ := Δ) (.refl b)
  have room := replaceBound (leftField ctl).symmEq (.refl _) (prevAllowance fuel)
  have archive := save k N src₀.log b x room
  have hit := (mapTwo Lists.lookup (Proof.conjLeft step) (.refl _)).eqTrans (Proof.conjLeft archive)
  exact .conjIntro (remember archive hit)
    (changeBoard (.conjLeft (.conjRight step)) (allThree _ _ _ _ _))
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
