import TimeTravelZF.BoundaryTablePagePairs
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

def firstPage (k : Nat) (N : Term n) (row : Row n) :=
  Series.body k N row.log (debit row.board) .zero 1

def prepared (k : Nat) (N a v h : Term n) (row : Row n) :=
  Formula.conj (trio k row.board N a v h)
    (.conj (.eq (width k row.board) (Ordinary.bump 3 v))
      (.eq (size row.log) (Ordinary.bump 3 h)))

def draw (step : Proof Δ (matchesRow dst₀ (History.Insertion.issue k cfg src₀ x))) :
    let b := debit src₀.board
    Proof Δ (prepared k cfg.budget (level k b x) (width k b) (size src₀.log) dst₀) := by
  let b := debit src₀.board
  let a := level k b x
  let p := src₀.log
  let N := cfg.budget
  have eq := Proof.conjLeft (Proof.conjRight step)
  have len := (History.Insertion.lengthEq (Δ := Δ) k N p b x a).eqTrans
    (mapOne .succ ((History.Insertion.lastEq k N p b x a).eqTrans
      (mapOne .succ (History.Insertion.middleEq k N p b x))))
  have log := (Target.appendSize (Δ := Δ) (History.Insertion.secondLog k N p b x)
    (History.Insertion.firstRoof k N p b x a)).eqTrans
    (mapOne .succ ((Target.appendSize (History.Insertion.firstLog p b)
      (History.Insertion.base k N p b x)).eqTrans (mapOne .succ (Target.appendSize p b))))
  exact .conjIntro (changeBoard eq (allThree _ _ _ _ _)) (.conjIntro
    ((mapOne (Machine.width k) eq).eqTrans len) ((mapOne Lists.size (Proof.conjLeft step)).eqTrans log))

def stored (step : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (old : Proof Δ (prepared k (header g).budget a v h (Batch.Mixed.now k policy g i))) :
    let N := (header g).budget
    let src := Batch.Mixed.now k policy g i
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    let past := firstPage k N src
    Proof Δ (Support.stored N (fst (snapshot k dst.log dst.board)) (page k N dst)
      (Ordinary.bump 2 v) (Ordinary.bump 2 h) .one (Prefix.Check.body k past)) := by
  let N := (header g).budget
  let src := Batch.Mixed.now k policy g i
  let dst := Batch.Mixed.now k policy g (.unary .succ i)
  let p := src.log
  let b := debit src.board
  let past := firstPage k N src
  have data := Proof.conjRight (Proof.conjRight step)
  have eq := Proof.conjLeft (Proof.conjRight data)
  have pos := (Frame.debitWidth k src.board).eqTrans (Proof.conjLeft (Proof.conjRight old))
  have clock := Proof.conjRight (Proof.conjRight old)
  have pos₁ := (Series.next (Δ := Δ) k N p b .zero 0).eqTrans (mapOne .succ pos)
  have time₁ := (Target.appendSize p b).eqTrans (mapOne .succ clock)
  have slot := (mapTwo Lists.lookup (Proof.conjLeft data) time₁.symmEq).eqTrans
    (Series.archived (l := 1) (h := 2) k N p b .zero (by decide))
  have len : Proof Δ (.eq (Travel.width (Prefix.Check.body k past)) (Ordinary.bump 4 v)) :=
    (Birth.pageSize (Δ := Δ) (k := k) (u := past) (past := Prefix.Check.body k past)
      (pairFields.left _ _)).eqTrans pos₁
  have last := Proof.conjRight (Proof.conjRight (Proof.conjLeft old))
  have a₀ := inSeries N p 1 last
  have a₁ := normalize pos clock (Series.ordinaryAt (l := 0) (h := 1) k N p b .zero (by decide))
  have b₀ := inSeries N dst.log 1 (onBoard eq (inSeries N p 2 last))
  have b₁ := inSeries N dst.log 1 (onBoard eq (normalize pos clock
    (Series.ordinaryAt (l := 0) (h := 2) k N p b .zero (by decide))))
  have b₂ := inSeries N dst.log 1 (onBoard eq (normalize pos₁ time₁
    (Series.ordinaryAt (l := 1) (h := 2) k N p b .zero (by decide))))
  exact .conjIntro (pageSlot k _ slot) (.conjIntro len (.conjIntro (projected a₀)
    (.conjIntro (projected a₁) (.conjIntro (projected b₀)
      (.conjIntro (projected b₁) (projected b₂))))))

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
