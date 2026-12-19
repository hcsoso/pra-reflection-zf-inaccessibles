import TimeTravelZF.BoundaryTableNestedBankAccessRun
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

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Row n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

namespace Fresh
variable {shelf : Term n}
open Lowering

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.Positive.FirstCut (pairCommand pairEq)
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

namespace Dispatch

namespace Decode
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (proofValue)

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutWidth)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control renaming recover → recoverCurrent
variable {scanner : Program 3}

namespace SourceLog

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutGrade)

namespace Schedule

namespace Controller
variable {emit : Program 3}

namespace Labels
open Transfer.Dest
open Cert.Vault.Special.Mixed (selectLive selectZero)
open Depth.Ledger
variable {labels : Term n}

namespace BankTrace

namespace Span
open Ledger (timeAt)

def draw (passed : Proof Δ (Inputs.passes (Batch.Mixed.check k policy) i g))
    (cmd : Proof Δ (.eq (Batch.Mixed.action k policy g i) (Batch.Mixed.numeralRow x j)))
    (ok : Proof Δ (Batch.allowed k (Batch.Mixed.now k policy g i) x)) :
    Proof Δ (.conj (Inputs.passes (Batch.Mixed.check k policy) (.unary .succ i) g)
      (matchesRow (Batch.Mixed.now k policy g (.unary .succ i))
        (Batch.write k (header g) (Batch.Mixed.now k policy g i) x j))) :=
  .conjIntro ((Inputs.yes (Batch.Mixed.give (policy := policy) (g := g) (i := i)
      (Batch.Mixed.numeralOK cmd ok (fst g)))).eqTrans passed)
    (decodeEq ((Batch.Mixed.succEq k policy g i).eqTrans
      (Batch.Mixed.numeralEq cmd k (fst g) (Batch.Mixed.reg k policy g i))))

def afterCharge (h : Proof Δ (marked k b y)) : Proof Δ (marked k (debit b) y) := by
  have hy := Proof.conjLeft h
  have le := ordinaryPoint h
  have raw := actualSlot hy le
  have same : Proof Δ (Return.ordinary k (debit b) y (Span.raw k b y)) :=
    (Return.readEq _ le).eqTrans ((mapTwo Lists.lookup (pairFields.left _ _) (.refl _)).eqTrans
      ((Return.readEq _ le).symmEq.eqTrans raw))
  exact previous (Batch.chargedLive hy) hy ((Identity.raw same).eqTrans (Identity.raw raw).symmEq) h

def completed (k : Nat) (init : Program 1) (emit decide : Program 3) (a i L y j : Term n) :=
  let pol := strategy k init emit decide
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  let x := below (below y)
  let r := Batch.write k (header g) src x j
  Formula.conj (Inputs.passes (Batch.Mixed.check k pol) (.unary .succ i) g)
    (.conj (matchesRow dst r)
    (.conj (.eq (tape k init emit decide g (.unary .succ i)) (Prefix.tags L j))
    (.conj (BankSeed.aligned (Prefix.tags L j) dst.log)
      (result k (header g).budget src.log (debit src.board) L x (below y) y j))))

def execute (passed : Proof Δ (Inputs.passes (Batch.Mixed.check k (strategy k init emit decide))
      i (SourceBudget.input k a)))
    (eq : Proof Δ (.eq (tape k init emit decide (SourceBudget.input k a) i) L))
    (sync : Proof Δ (.eq (size L) (size (Batch.Mixed.now k (strategy k init emit decide)
      (SourceBudget.input k a) i).log)))
    (hit : Proof Δ (marked k (Batch.Mixed.now k (strategy k init emit decide)
      (SourceBudget.input k a) i).board y))
    (fuel : Proof Δ (nonzeroTerm (Frame.fuel (Batch.Mixed.now k (strategy k init emit decide)
      (SourceBudget.input k a) i).board)))
    (cmd : Proof Δ (.eq (Batch.Mixed.action k (strategy k init emit decide) (SourceBudget.input k a) i)
      (Batch.Mixed.numeralRow (below (below y)) j))) :
    Proof Δ (completed k init emit decide a i L y j) := by
  let g := SourceBudget.input k a
  have h := unpack (supportAt passed hit)
  have step := draw passed cmd (.conjIntro fuel h.hx)
  have al := alignedAt eq sync
  have token := afterCharge hit
  have ready := debitState (Span.reached passed)
  have charged := unpack (read (Proof.conjLeft ready) token)
  have stored := Prefix.matchesAt (header g).budget j charged.hx al
  have logEq := Proof.conjLeft (Proof.conjRight step)
  exact .conjIntro (.conjLeft step) (.conjIntro (.conjRight step)
    (.conjIntro (advanceRow eq cmd) (.conjIntro (BankSeed.rewrite logEq stored)
      (supplyRow _ j charged token al))))

end Span

end BankTrace

end Labels

end Controller

end Schedule

end SourceLog

end Decode

end Dispatch

end Fresh
end Shelf
end Nested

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
