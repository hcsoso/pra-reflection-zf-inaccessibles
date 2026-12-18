import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRoof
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

namespace Cutting
variable {fallback : Program 3}

def ticket (k : Nat) : Program 3 :=
  Batch.Mixed.wrap ((Command.drawCode k).apply₂ regPart (Program.nodeCode.apply₂ (.zero 3) (.zero 3)))

def ticketEq (k : Nat) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (ticket k) i (pair v x) g)
      (Batch.Mixed.original (Command.issueDraw k (Generate.decode v).board (Permanent.roof .zero)))) := by
  let ys := Generate.triple i (pair v x) g
  have eq := (binaryComp (Command.drawCode k) regPart (Program.nodeCode.apply₂ (.zero 3) (.zero 3)) ys
    (regEq (Δ := Δ) i g (.refl _))
    (binaryComp .nodeCode (.zero 3) (.zero 3) ys (.equation (.zero ys)) (.equation (.zero ys)))).eqTrans
    (Command.drawCodeEq _ _ _)
  exact (Batch.Mixed.wrapEq _ _ _ _).eqTrans (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) eq))

def sendAt (k : Nat) (rest : Program 3) := switchAt 5 (ticket k) (switchAt 6 Block.roofTicket rest)
def emitAt (k : Nat) (rest : Program 3) := Unary.emitAt (sendAt k rest)
def resumeCode (k : Nat) : Program 3 :=
  Prepare.router.apply₃ (.proj 2) regPart
    (Schedule.selectCode.apply₁ ((Decode.program k).apply₂ (.proj 2) (Dispatch.nextTag 5)))

def routed (k : Nat) (g v y : Term n) :=
  Term.ternary Prepare.router g v (.unary Schedule.selectCode
    (.binary (Decode.program k) g (tagged 6 (pair v y))))

def resumeEq (k : Nat) (i v g y : Term n) :
    Proof Δ (.eq (.ternary (resumeCode k) i (pair v (tagged 5 y)) g) (routed k g v y)) := by
  let σ := Generate.triple i (pair v (tagged 5 y)) g
  exact ternaryComp Prepare.router (.proj 2) regPart _ σ (.equation (.proj 2 σ))
    (regEq i g (.refl _)) (unaryComp Schedule.selectCode _ σ
      (binaryComp (Decode.program k) (.proj 2) (Dispatch.nextTag 5) σ
        (.equation (.proj 2 σ)) (Dispatch.nextEq 5 _ _ _ _)))

def decideAt (k : Nat) (fallback : Program 3) :=
  Unary.decideAt (switchAt 5 (Dispatch.nextTag 4) (switchAt 6 (resumeCode k) fallback))

def emit4 (k : Nat) (rest : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Block.tickets k (emitAt k rest)) i (pair v (tagged 4 x)) g)
      (Batch.Mixed.original (Command.issueDraw k (Generate.decode v).board (Permanent.roof .zero)))) :=
  (Dispatch.skip (j := 4) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 4) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 4) (a := 13) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 4) (a := 14) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 4) (a := 8) (by decide) _ _ _ _ _ _).eqTrans
    ((hit 4 _ _ _ _ _ _).eqTrans (ticketEq _ _ _ _ _))))))

def decide4 (k : Nat) (fallback : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Block.updatesAt (Shared.update k (decideAt k fallback))) i (pair v (tagged 4 x)) g)
      (tagged 5 (pair v x))) :=
  (Dispatch.skip (j := 4) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 4) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 4) (a := 13) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 4) (a := 14) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 4) (a := 15) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 4) (a := 8) (by decide) _ _ _ _ _ _).eqTrans
    ((hit 4 _ _ _ _ _ _).eqTrans (Dispatch.nextEq 4 _ _ _ _)))))))

def emit5 (k : Nat) (rest : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Block.tickets k (emitAt k rest)) i (pair v (tagged 5 x)) g)
      (Batch.Mixed.original (Command.issuePair (Generate.decode v).board .zero))) :=
  (Dispatch.skip (j := 5) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 5) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 5) (a := 13) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 5) (a := 14) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 5) (a := 8) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 5) (a := 5) (by decide) _ _ _ _ _ _).eqTrans
    ((hit 5 _ _ _ _ _ _).eqTrans (Block.roofEq _ _ _ _)))))))

def decide5 (k : Nat) (fallback : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Block.updatesAt (Shared.update k (decideAt k fallback))) i (pair v (tagged 5 x)) g)
      (routed k g v x)) :=
  (Dispatch.skip (j := 5) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 5) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 5) (a := 13) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 5) (a := 14) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 5) (a := 15) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 5) (a := 8) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 5) (a := 5) (by decide) _ _ _ _ _ _).eqTrans
    ((hit 5 _ _ _ _ _ _).eqTrans (resumeEq _ _ _ _ _))))))))

def carried (step : Proof Δ (Batch.Mixed.roofResult k policy (SourceBudget.input k a) i))
    (len : Proof Δ (.eq (size labels) (size (Batch.Mixed.now k policy (SourceBudget.input k a) i).log)))
    (src : let g := SourceBudget.input k a
           let r := Batch.Mixed.now k policy g i
           Proof Δ (Shelf.valid k (header g).budget table r.log r.board log bound w ctx xs cs))
    (old : let r := Batch.Mixed.now k policy (SourceBudget.input k a) i
           Proof Δ (checks labels (snapshot k r.log r.board) ctx xs cs)) :
    let g := SourceBudget.input k a
    let r := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (.conj (Shelf.valid k (header g).budget table r.log r.board log bound w ctx xs cs)
      (checks (padLabels labels 1) (snapshot k r.log r.board) ctx xs cs)) := by
  have pass := Inputs.previous (Proof.conjLeft step)
  have state := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached pass))
  have h := Unary.roofs 1 (Unary.charge (.conjIntro state (.conjIntro (Clocked.reached pass)
    (.conjIntro len (.conjIntro src old)))))
  have out := Proof.conjRight (Proof.conjRight (Proof.conjRight h))
  have data := Proof.conjRight (Proof.conjRight step)
  have pages := Proof.conjLeft data
  have board := Proof.conjLeft (Proof.conjRight data)
  exact .conjIntro (Shelf.rows (.conjLeft out)
    (fun hit => Nested.change (PRA.under _ pages) (PRA.under _ board) hit))
    (Tail.change (Paste.viewEq k pages board) (.conjRight out))

end Cutting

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
