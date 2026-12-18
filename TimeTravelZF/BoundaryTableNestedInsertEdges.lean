import TimeTravelZF.BoundaryTableNestedActiveJoin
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

namespace Active
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
open Nested.Right (moved projections renew)


namespace Edges
open Travel.Birth (boundedEdge)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge birthEdge chargeEdge)
open Ledger.Facts (pt)

def endpoints (k : Nat) (src : Row n) (x w j l : Term n) :=
  let y := pt w l
  Formula.conj (Inputs.inRange (Env.obj w) j)
    (.conj (Inputs.inRange (Env.obj w) l)
    (.conj (.eq x (pt w j))
    (.conj (.eq (.binary (Machine.roof k) (debit src.board) y) .one)
      (boundedEdge (snapshot k src.log src.board) x y))))

def atRow (k : Nat) (src : Row n) (x y : Term n) :=
  boundedEdge (snapshot k src.log src.board) x y

def addRoofs (step : Proof Δ (matchesRow dst (History.Insertion.issue k cfg src x)))
    (old : Proof Δ (boundedEdge (snapshot k (savedPage src.log (debit src.board))
      (History.Insertion.base k cfg.budget src.log (debit src.board) x)) a b)) :
    Proof Δ (atRow k dst a b) := by
  let u := debit src.board
  let e := level k u x
  let N := cfg.budget
  let r := History.Insertion.base k N src.log u x
  let s := History.Insertion.firstRoof k N src.log u x e
  have first := birthEdge N .one e .one (.binary (Machine.upperEdges k) r e) old
  have second := birthEdge N .one e .one (.binary (Machine.upperEdges k) s e) first
  exact Travel.Birth.moveEdge (Paste.viewEq k (.conjLeft step) (.conjLeft (.conjRight step))) second

def born (step : Proof Δ (matchesRow dst (History.Insertion.issue k cfg src x)))
    (roof : Proof Δ (.eq (.binary (Machine.roof k) (debit src.board) y) .one))
    (edge : Proof Δ (atRow k src x y)) :
    Proof Δ (.conj (atRow k dst x (width k src.board)) (atRow k dst (width k src.board) y)) := by
  let N := cfg.budget
  let p := src.log
  let b := debit src.board
  have data := unpackEdge (chargeEdge edge)
  have hx := Proof.conjLeft data
  have hy := Proof.conjLeft (Proof.conjRight data)
  have hit := Proof.conjRight (Proof.conjRight data)
  have low := BankSeed.insertEdge N p .zero hx
  have high := Numerals.underTop N p .zero hy roof hit
  have fresh := Numerals.fresh (Δ := Δ) k N p b .zero x
  have a := Reserve.after N p .zero (level k b x) .zero (.binary (Machine.insertEdges k) b x) hx
  have d := Reserve.after N p .zero (level k b x) .zero (.binary (Machine.insertEdges k) b x) hy
  have eq := Frame.debitWidth (Δ := Δ) k src.board
  exact .conjIntro (addRoofs step (Paste.reindex (.refl _) eq (projectEdge _ a fresh low)))
    (addRoofs step (Paste.reindex eq (.refl _) (projectEdge _ fresh d high)))

def pairMove (step : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (old : Proof Δ (atRow k (Batch.Mixed.now k policy g i) x y)) :
    Proof Δ (atRow k (Batch.Mixed.now k policy g (.unary .succ i)) x y) := by
  let src := Batch.Mixed.now k policy g i
  let N := (header g).budget
  let b := debit src.board
  let u := Series.body k N src.log b .zero 1
  have first := birthEdge N (Series.flag 0) .zero .one (.binary (Machine.upperEdges k) b .zero) (chargeEdge old)
  have second := birthEdge N (Series.flag 1) .zero .one (.binary (Machine.upperEdges k) u .zero) first
  have eq := Proof.conjRight (Proof.conjRight step)
  exact Travel.Birth.moveEdge (Paste.viewEq k (.conjLeft eq) (.conjLeft (.conjRight eq))) second

def travel (step : Proof Δ (Batch.Mixed.returned k policy g i p b))
    (old : Proof Δ (atRow k (Batch.Mixed.now k policy g i) x y)) :
    let v := Batch.Mixed.callerPage k (header g).budget p b
    Proof Δ (atRow k (Batch.Mixed.now k policy g (.unary .succ i)) (Merge.image k v x) (Merge.image k v y)) := by
  let v := Batch.Mixed.callerPage k (header g).budget p b
  let q := Batch.Mixed.callerFields k (header g).budget p b
  have eq := Proof.conjRight (Proof.conjRight step)
  exact Travel.Birth.moveEdge (Paste.viewEq k (.conjLeft eq) (.conjLeft (.conjRight eq)))
    (Paste.copyEdge v q old)

def follow (run : Proof Δ (Batch.Mixed.finishedAt k policy g i p b L))
    (old : Proof Δ (atRow k (Batch.Mixed.now k policy g (.unary .succ i)) x y)) :
    let v := Batch.Mixed.callerPage k (header g).budget p b
    Proof Δ (atRow k (Batch.Mixed.now k policy g (Ordinary.bump 4 i)) (Merge.image k v x) (Merge.image k v y)) :=
  travel (.conjLeft (.conjRight (.conjRight run)))
    (pairMove (.conjLeft (.conjRight run)) (pairMove (.conjLeft run) old))

end Edges

end Active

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
