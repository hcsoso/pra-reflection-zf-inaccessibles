import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastDispatch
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

namespace Service
namespace Least
namespace Routing
variable {other alternate fallback : Program 3}

def switch (yes no : Program 3) :=
  Program.ifZero.apply₃ (Program.pred.apply₁ (Program.pred.apply₁ (modeCode.apply₁ queuePart))) yes no

def hitTwo (yes no : Program 3) (i v g : Term n)
    (test : Proof Δ (.eq (.unary modeCode q) (.numeral 2))) :
    Proof Δ (.eq (.ternary (switch yes no) i (pair v q) g) (.ternary yes i (pair v q) g)) := by
  let σ := Generate.triple i (pair v q) g
  have h := (unaryComp modeCode queuePart σ (queueEq (Δ := Δ) i g (.refl _))).eqTrans test
  have e := (unaryComp .pred _ σ h).eqTrans (predSucc .one)
  have d := (unaryComp .pred _ σ e).eqTrans (predSucc .zero)
  exact (ternaryComp .ifZero _ yes no σ d (.refl _) (.refl _)).eqTrans (zeroBranch _ _)

def skipTwo {d : Nat} (yes no : Program 3) (i v g : Term n)
    (test : Proof Δ (.eq (.unary modeCode q) (.numeral (d+3)))) :
    Proof Δ (.eq (.ternary (switch yes no) i (pair v q) g) (.ternary no i (pair v q) g)) := by
  let σ := Generate.triple i (pair v q) g
  have h := (unaryComp modeCode queuePart σ (queueEq (Δ := Δ) i g (.refl _))).eqTrans test
  have e := (unaryComp .pred _ σ h).eqTrans (predSucc (.numeral (d+2)))
  have z := (unaryComp .pred _ σ e).eqTrans (predSucc (.numeral (d+1)))
  exact (ternaryComp .ifZero _ yes no σ z (.refl _) (.refl _)).eqTrans (succBranch _ _ _)

def emitSelected (k : Nat) (P : Program 3) : Program 3 :=
  (Redirect.tickets k).apply₃ (.proj 0)
    (Program.pairCode.apply₂ (leftCode.apply₁ (.proj 1)) P) (.proj 2)

def updateSelected (k : Nat) (P : Program 3) : Program 3 :=
  let j := leftCode.apply₁ (.proj 0 : Program 3)
  let v := rightCode.apply₁ (.proj 0 : Program 3)
  let u := leftCode.apply₁ (.proj 1 : Program 3)
  let next := P.apply₃ j (Program.pairCode.apply₂ v queuePart) (.proj 2)
  (Redirect.updates k).apply₃ (.proj 0) (Program.pairCode.apply₂ u next) (.proj 2)

def emitEq (k : Nat) (P : Program 3) (j v q g : Term n) :
    Proof Δ (.eq (.ternary (emitSelected k P) j (pair v q) g)
      (.ternary (Redirect.tickets k) j (pair v (.ternary P j (pair v q) g)) g)) := by
  let σ := Generate.triple j (pair v q) g
  have reg := (unaryComp .leftCode (.proj 1) σ (Proof.equation (Δ := Δ) (.proj 1 σ))).eqTrans
    (pairFields.left v q)
  exact ternaryComp _ (.proj 0) _ (.proj 2) σ (.equation (.proj 0 σ))
    (binaryComp .pairCode _ P σ reg (.refl _)) (.equation (.proj 2 σ))

def afterEq (k : Nat) (P : Program 3) (j v u q g : Term n) :
    Proof Δ (.eq (.ternary (updateSelected k P) (pair j v) (pair u q) g)
      (.ternary (Redirect.updates k) (pair j v) (pair u (.ternary P j (pair v q) g)) g)) := by
  let σ := Generate.triple (pair j v) (pair u q) g
  have pre : Proof Δ (.eq (.app (.proj 0) σ) (pair j v)) := .equation (.proj 0 σ)
  have cur : Proof Δ (.eq (.app (.proj 1) σ) (pair u q)) := .equation (.proj 1 σ)
  have clock := (unaryComp .leftCode _ σ pre).eqTrans (pairFields.left _ _)
  have old := (unaryComp .rightCode _ σ pre).eqTrans (pairFields.right _ _)
  have reg := (unaryComp .leftCode _ σ cur).eqTrans (pairFields.left _ _)
  have same := binaryComp .pairCode _ queuePart σ old (queueEq (pair j v) g (Proof.refl (pair u q)))
  have sel := ternaryComp P _ _ (.proj 2) σ clock same (.equation (.proj 2 σ))
  exact ternaryComp _ (.proj 0) _ (.proj 2) σ pre
    (binaryComp .pairCode _ _ σ reg sel) (.equation (.proj 2 σ))

def via (k : Nat) (init : Program 1) (rest fallback P : Program 3) : Program 3 :=
  P.apply₃ (.proj 0)
    ((Controller.program k init (Block.tickets k (emitAt k rest)) (Block.updatesAt (update k fallback))).apply₂
      (.proj 0) (.proj 2)) (.proj 2)

def viaEq (P : Program 3)
    (h : Proof Δ (.eq (Block.queued k init (emitAt k rest) (update k fallback) g i) q)) :
    let pol := Block.policyAt k init (emitAt k rest) (update k fallback)
    let v := Batch.Mixed.reg k pol g i
    Proof Δ (.eq (.ternary (via k init rest fallback P) i v g) (.ternary P i (pair v q) g)) := by
  let ys := Generate.triple i (Batch.Mixed.reg k (Block.policyAt k init (emitAt k rest) (update k fallback)) g i) g
  have e := Controller.sync (Δ := Δ) k init (Block.tickets k (emitAt k rest)) (Block.updatesAt (update k fallback)) g i
  exact ternaryComp P (.proj 0) _ (.proj 2) ys (.equation (.proj 0 ys))
    ((binaryComp (Controller.program k init (Block.tickets k (emitAt k rest)) (Block.updatesAt (update k fallback)))
      (.proj 0) (.proj 2) ys (.equation (.proj 0 ys)) (.equation (.proj 2 ys))).eqTrans
        (e.eqTrans (mapTwo .pairCode (.refl _) h))) (.equation (.proj 2 ys))

end Routing
end Least
end Service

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
