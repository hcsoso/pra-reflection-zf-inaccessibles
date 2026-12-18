import TimeTravelZF.BoundaryTableNestedLinkedBookCollectArithmeticChecked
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

namespace Source

namespace Selected
open Separate
open Support.Check.Origin (leftHole rightHole)

namespace Tail
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (leftGeometry riseReturned syncSaved)

namespace Book
open Store (ctxOf xsOf pageOf)

namespace Collection

namespace ArithmeticReturn

def cast (e : Proof Δ (.eq a ctx)) (h : Proof Δ (.eq b xs))
    (rows : Proof Δ (Deep.aligned ctx xs cs)) : Proof Δ (Deep.aligned a b cs) := by
  have len := mapOne Lists.size e
  have data := Proof.conjRight rows
  exact .conjIntro ((mapOne Lists.size h).eqTrans ((Proof.conjLeft rows).eqTrans len.symmEq))
    (.conjIntro ((Proof.conjLeft data).eqTrans len.symmEq)
      ((mapTwo (Inputs.check (Inputs.inspect Deep.test)) len
        (mapTwo .pairCode (.refl _) (mapTwo .pairCode e (mapTwo .pairCode h (.refl _))))).eqTrans
          (.conjRight data)))

def append (old : Proof Δ (Deep.Saved.valid log shelf))
    (index : Proof Δ (.eq (Links.number r) (size log)))
    (rows : Proof Δ (Deep.aligned (Links.context r) (Annotation.deps t) cs)) :
    Proof Δ (Deep.Saved.valid (Travel.snoc log (Links.target t r)) (Travel.snoc shelf cs)) := by
  have len := Proof.conjLeft old
  have slot := (mapTwo Lists.lookup (.refl (Travel.snoc shelf cs)) (index.eqTrans len)).eqTrans
    (Travel.Birth.last shelf cs)
  exact .conjIntro ((Travel.Birth.length _ _).eqTrans ((mapOne .succ len).eqTrans
    (Travel.Birth.length _ _).symmEq))
    (Entries.append (Entries.move (.conjRight old) (fun h => Deep.Saved.preserve cs h))
      (Deep.Saved.encode (Deep.Saved.assign slot rows)))

def seed : Proof Δ (checks .zero .zero .zero .zero .zero) := Deep.start

def cut (k : Nat) (N pc F l w : Term n) (mid : Row n) (old : Proof Δ (checks log shelf ctx xs cs)) :
    let newLog := Cutting.extended k N pc F l log w xs ctx mid
    let c := Cutting.cert k N pc F l log w xs ctx mid
    let x := Cutting.value k N pc l w xs mid
    Proof Δ (checks newLog (Travel.snoc shelf cs) (TreeScan.push (Exit.neg F) ctx)
      (TreeScan.push x xs) (TreeScan.push c cs)) := by
  let t := Cutting.memo k N pc l w xs mid
  let r := reference log F ctx .zero .zero
  have pivot := Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t))))))
  have fields := Annotation.tail (Annotation.tail (Annotation.tail pivot))
  have ref := Annotation.head (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) r)))
  exact .conjIntro (append (t := t) (r := r) (.conjLeft old) (Annotation.head (Proof.refl r))
    (cast ref (Annotation.tail fields) (.conjRight old)))
    (Deep.add (.conjRight old) (Deep.leaf (by decide) (Truth.denial _ _ _)))

def cutLaw (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  let d := Shared.update k (Cutting.decideAt k fallback)
  let g := SourceBudget.input k a
  let N := (header g).budget
  let pol := Block.policyAt k init (Cutting.emitAt k rest) d
  let mid := Batch.Mixed.now k pol g (.unary .succ i)
  let F := TreeScan.argument x
  let l := lhs x
  let newLog := Cutting.extended k N pc F l log w xs ctx mid
  let c := Cutting.cert k N pc F l log w xs ctx mid
  let y := Cutting.value k N pc l w xs mid
  Formula.imp (live k init (Cutting.emitAt k rest) d scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled cutRule scanner x ctx) (.imp (checks log shelf ctx xs cs)
      (.conj (Cutting.child k init rest fallback scanner a i table pc x log labels w shelf ctx xs cs)
        (checks newLog (Travel.snoc shelf cs) (TreeScan.push (Exit.neg F) ctx)
          (TreeScan.push y xs) (TreeScan.push c cs)))))

def cutProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (cutLaw k init rest fallback scanner a i table pc x log labels w shelf ctx xs cs next) :=
  .impIntro (.impIntro (.impIntro (.conjIntro
    (Cutting.enter (next := next) (xs := xs) (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero))))
    (cut k _ _ _ _ _ _ (.logical (.premise .zero))))))

def cutInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (cutLaw k init rest fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact cutProof _ _ _ _ _ _ _ _ _ _ _ _ _


end ArithmeticReturn

end Collection

end Book

end Tail

end Selected

end Source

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
