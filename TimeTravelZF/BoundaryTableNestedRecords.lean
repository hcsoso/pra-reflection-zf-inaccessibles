import TimeTravelZF.BoundaryTableNestedLabelRun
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

namespace Records
open Support.Check.Origin (leftHole rightHole)

def holds (k : Nat) (scanner : Program 3) (a table p log shelf : Term n) :=
  Formula.conj (SourceLog.holds k scanner a log)
    (Store.holds k (header (SourceBudget.input k a)).budget table p log shelf)

def triple (step : Proof Δ (matchesRow dst (History.Insertion.issue k cfg src x)))
    (old : Proof Δ (holds k scanner a table src.log log shelf)) :
    Proof Δ (holds k scanner a table dst.log log shelf) := by
  let b := debit src.board
  let N := cfg.budget
  have first := Store.growArchive b (Proof.conjRight old)
  have second := Store.growArchive (History.Insertion.base k N src.log b x) first
  have third := Store.growArchive
    (History.Insertion.firstRoof k N src.log b x (level k b x)) second
  exact .conjIntro (.conjLeft old) (Store.relocate (.conjLeft step) third)

def register (pc f w : Term n)
    (old : Proof Δ (holds k scanner a table p log shelf)) :
    let N := (header (SourceBudget.input k a)).budget
    Proof Δ (holds k scanner a table (Series.logAt k N p b .zero 2)
      (nextLog k N log f p b pc w) (Travel.snoc shelf .zero)) := by
  let N := (header (SourceBudget.input k a)).budget
  let t := specialNote k N p b pc w
  let r := specialRef log f
  let u := Series.body k N p b .zero 1
  have store := Store.growArchive u (Store.growArchive b (Proof.conjRight old))
  have noteEq := Proof.refl (Δ := Δ) t
  have pivot := Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail noteEq)))))
  have stamp := (mapOne .leftCode (mapOne .rightCode (Annotation.head pivot))).eqTrans
    (timeEq _ _ _)
  have pos := (indexAt (Δ := Δ) t r).eqTrans ((mapOne .succ stamp).eqTrans
    (Saved.nextTime k N p b .zero 0).symmEq)
  have slot := (mapTwo Lists.lookup (.refl _) pos).eqTrans (Series.pageLast (savedPage p b) u)
  have addr := Annotation.tail (Annotation.tail pivot)
  have fields := Annotation.tail addr
  have ref := Annotation.head (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) r)))
  exact .conjIntro (SourceLog.service (.conjLeft old) (Annotation.head addr))
    (Store.appendTarget store (Grid.inside slot)
      (Store.retag (Annotation.head fields) ref (Annotation.tail fields) (.refl _)
        (Shelf.empty _ _ _ _ _ _ _ _)))

def pairStep (pc f w : Term n)
    (step : Proof Δ (Batch.Mixed.pairResult k policy (SourceBudget.input k a) i))
    (old : Proof Δ (holds k scanner a table (Batch.Mixed.now k policy (SourceBudget.input k a) i).log log shelf)) :
    let g := SourceBudget.input k a
    let src := Batch.Mixed.now k policy g i
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (holds k scanner a table dst.log (nextLog k (header g).budget log f src.log (debit src.board) pc w)
      (Travel.snoc shelf .zero)) := by
  have both := register (b := debit (Batch.Mixed.now k policy (SourceBudget.input k a) i).board) pc f w old
  exact .conjIntro (.conjLeft both)
    (Store.relocate (.conjLeft (.conjRight (.conjRight step))) (.conjRight both))

def through (pc w c : Term n)
    (step : Proof Δ (matchesRow (Batch.Mixed.now k policy (SourceBudget.input k a) (.unary .succ i))
      (History.Insertion.issue k (header (SourceBudget.input k a))
        (Batch.Mixed.now k policy (SourceBudget.input k a) i) x)))
    (post : Proof Δ (Batch.Mixed.finishedAt k policy (SourceBudget.input k a) i p b (.numeral 12)))
    (old : Proof Δ (holds k scanner a table (Batch.Mixed.now k policy (SourceBudget.input k a) i).log log shelf)) :
    let g := SourceBudget.input k a
    let src := Batch.Mixed.now k policy g i
    let dst := Batch.Mixed.now k policy g (Ordinary.bump 4 i)
    Proof Δ (holds k scanner a table dst.log (finalLog k policy g i log pc w c src) (padLabels shelf 2)) := by
  let src := Batch.Mixed.now k policy (SourceBudget.input k a) i
  let v := width k src.board
  let h := size src.log
  have left := pairStep pc (leftHole c) (triggerFrame 3 w v c h) (.conjLeft post) (triple step old)
  have right := pairStep pc (rightHole c) (triggerFrame 4 w v c h) (.conjLeft (.conjRight post)) left
  have ret := Proof.conjLeft (Proof.conjRight (Proof.conjRight post))
  exact .conjIntro (.conjLeft right)
    (Store.relocate (.conjLeft (.conjRight (.conjRight ret))) (.conjRight right))

end Records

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
