import TimeTravelZF.BoundaryTablePairRegistration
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

open Support.Check.Origin (leftHole rightHole)
variable {src₀ dst₀ : Row n}

def triggerFrame (tag : Nat) (w v c h : Term n) :=
  Env.saved w v (pair (tagTerm tag c) h)

def atKey (k : Nat) (N : Term n) (src : Row n) :=
  Series.handle k N src.log (debit src.board) .zero 0

def firstKey (step : Proof Δ (matchesRow dst₀ (History.Insertion.issue k cfg src₀ x))) :
    Proof Δ (.eq (atKey k cfg.budget dst₀) (Ordinary.bump 3 (width k src₀.board))) := by
  let b := debit src₀.board
  let a := level k b x
  let N := cfg.budget
  have eq := Proof.conjLeft (Proof.conjRight step)
  have first := (History.Insertion.middleEq (Δ := Δ) k N src₀.log b x).eqTrans
    (mapOne .succ (Frame.debitWidth k src₀.board))
  have second := (History.Insertion.lastEq k N src₀.log b x a).eqTrans (mapOne .succ first)
  have third := (History.Insertion.lengthEq k N src₀.log b x a).eqTrans (mapOne .succ second)
  exact (Frame.debitWidth k dst₀.board).eqTrans ((mapOne (Machine.width k) eq).eqTrans third)

def secondKey (step : Proof Δ (Batch.Mixed.pairResult k policy g i)) :
    let N := (header g).budget
    Proof Δ (.eq (atKey k N (Batch.Mixed.now k policy g (.unary .succ i)))
      (Ordinary.bump 2 (atKey k N (Batch.Mixed.now k policy g i)))) := by
  let now := Batch.Mixed.now k policy g i
  let N := (header g).budget
  let b := debit now.board
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight step)))
  have len := (Series.next (Δ := Δ) k N now.log b .zero 1).eqTrans
    (mapOne .succ (Series.next k N now.log b .zero 0))
  exact (Frame.debitWidth k _).eqTrans ((mapOne (Machine.width k) eq).eqTrans len)

def bothEarly (step : Proof Δ (matchesRow (Batch.Mixed.now k policy g i)
      (History.Insertion.issue k (header g) src₀ x)))
    (pair₀ : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (early : Proof Δ (Env.live (width k src₀.board) (Env.obj w))) (c : Term n) :
    let v := width k src₀.board
    let h := Term.unary Lists.size src₀.log
    let N := (header g).budget
    Proof Δ (.conj (Env.live (atKey k N (Batch.Mixed.now k policy g i))
      (Env.obj (triggerFrame 3 w v c h)))
      (Env.live (atKey k N (Batch.Mixed.now k policy g (.unary .succ i)))
        (Env.obj (triggerFrame 4 w v c h)))) := by
  let v := width k src₀.board
  have eq := firstKey step
  have first := replaceBound eq.symmEq (.refl _) (withinNext (withinNext (withinNext early)))
  have wide := replaceBound eq.symmEq (.refl _) (withinNext (withinNext (withinSelf (.unary .succ v))))
  have next := secondKey pair₀
  have second := replaceBound next.symmEq (.refl _) (withinNext (withinNext first))
  have wider := replaceBound next.symmEq (.refl _) (withinNext (withinNext wide))
  exact .conjIntro (Env.saveLive _ first wide) (Env.saveLive _ second wider)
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
