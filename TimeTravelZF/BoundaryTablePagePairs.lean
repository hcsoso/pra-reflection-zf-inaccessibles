import TimeTravelZF.BoundaryTablePageBirth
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

def inSeries (N p : Term n) (len : Nat) (hit : Proof Δ (Return.ordinary k b x y)) :
    Proof Δ (Return.ordinary k (Series.body k N p (debit b) .zero len) x y) := by
  induction len with
  | zero => exact Frame.debitSlot hit
  | succ j ih => exact Frame.birthSlot _ _ _ _ _ _ ih

def trioSeries (p : Term n) (len : Nat) (old : Proof Δ (trio k b N a v h)) :
    Proof Δ (trio k (Series.body k N p (debit b) .zero len) N a v h) :=
  .conjIntro (inSeries _ _ _ (.conjLeft old))
    (.conjIntro (inSeries _ _ _ (.conjLeft (.conjRight old))) (inSeries _ _ _ (.conjRight (.conjRight old))))

def keep (step : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (old : Proof Δ (memory k (Batch.Mixed.now k policy g i) past (header g).budget a v h)) :
    Proof Δ (memory k (Batch.Mixed.now k policy g (.unary .succ i)) past (header g).budget a v h) := by
  let src := Batch.Mixed.now k policy g i
  let N := (header g).budget
  have data := Proof.conjRight (Proof.conjRight step)
  have board := Proof.conjLeft (Proof.conjRight data)
  have archive := Proof.conjLeft old
  have hit := Travel.Birth.old (cell (Series.body k N src.log (debit src.board) .zero 1) .zero)
    (Travel.Birth.old (cell (debit src.board) .zero) (Proof.conjLeft archive))
  exact .conjIntro (remember archive ((mapTwo Lists.lookup (.conjLeft data) (.refl _)).eqTrans hit))
    (changeBoard board (trioSeries src.log 2 (.conjRight old)))

def page (k : Nat) (N : Term n) (src : Row n) :=
  Prefix.Check.body k (Series.body k N src.log (debit src.board) .zero 1)

def stored (old : Proof Δ (memory k src₀ past N a v h)) :
    Proof Δ (Support.stored N (fst (snapshot k src₀.log src₀.board)) (page k N src₀) v h .zero
      (Prefix.Check.body k past)) := by
  have before := Proof.conjLeft old
  have facts := Proof.conjRight before
  have pair₀ := Proof.conjRight facts
  have len : Proof Δ (.eq (Travel.width (Prefix.Check.body k past)) (Ordinary.bump 2 v)) :=
    (Birth.pageSize (Δ := Δ) (k := k) (u := past) (past := Prefix.Check.body k past) (pairFields.left _ _)).eqTrans
    (Proof.conjLeft facts)
  have after := trioSeries src₀.log 1 (Proof.conjRight old)
  exact .conjIntro (pageSlot k _ (.conjLeft before)) (.conjIntro len
    (.conjIntro (projected (.conjLeft pair₀)) (.conjIntro (projected (.conjLeft (.conjRight pair₀)))
    (.conjIntro (projected (.conjLeft after)) (.conjIntro (projected (.conjLeft (.conjRight after)))
      (projected (.conjRight (.conjRight after))))))))

def demand (old : Proof Δ (memory k src₀ past N a v h)) (w c : Term n) (tag : Nat)
    (pos : Proof Δ (.eq v y)) :
    Proof Δ (Support.Check.demandAt N (fst (snapshot k src₀.log src₀.board))
      (page k N src₀) (triggerFrame tag w y c h) .zero) := by
  have arch := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjLeft old))))
  have room := replaceBound (pageFuel k past).symmEq (.refl _) arch
  refine Support.Check.refit (pos.eqTrans (Support.Check.savedRep w y (tagTerm tag c) h).symmEq)
    (savedKey w y (tagTerm tag c) h).symmEq (.refl _) (Support.Check.canonical (past := Prefix.Check.body k past) ?_)
  refine .conjIntro (stored old) (.conjIntro room (.impIntro (.absurd ?_)))
  exact .impElim (.succNotZero .zero) (Proof.symmEq assumeEq)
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
