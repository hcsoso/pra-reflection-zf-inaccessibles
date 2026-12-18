import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularResume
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
namespace Regular
namespace Initial
open Travel.Funding (terminal)
variable {other alternate : Program 3} {next : Term n}

def hold : Program 3 := Program.pairCode.apply₂ (constNat 3 17) (.proj 1)

def holdEq (i v g q : Term n) :
    Proof Δ (.eq (.ternary hold i (pair v q) g) (tagged 16 (pair v q))) :=
  binaryComp .pairCode _ (.proj 1) (Generate.triple i (pair v q) g)
    (numeralEquation _ _) (.equation (.proj 1 _))

def send (k : Nat) (other rest : Program 3) :=
  Regular.program k other (Refill.roof (switchAt 17 Block.roofTicket (switchAt 4 (choose reset rest) rest)))

def respond (k : Nat) (alternate fallback : Program 3) :=
  Regular.next alternate (Refill.decider k (switchAt 17 (Resume.program k) (switchAt 4 (choose hold fallback) fallback)))

def emit3 (k : Nat) (other rest : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Block.tickets k (emitAt k (send k other rest))) i (pair v (tagged 3 x)) g)
      (.ternary (choose reset rest) i (pair v (tagged 3 x)) g)) :=
  (Dispatch.skip (j := 3) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 13) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 14) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 8) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 5) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 6) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 3) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 9) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 10) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 16) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 17) (by decide) _ _ _ _ _ _).eqTrans
    (hit 3 _ _ _ _ _ _))))))))))))

def emit16 (k : Nat) (other rest : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Block.tickets k (emitAt k (send k other rest))) i (pair v (tagged 16 x)) g)
      (.ternary (Block.roofTicket) i (pair v (tagged 16 x)) g)) :=
  (Dispatch.skip (j := 16) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 16) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 16) (a := 13) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 16) (a := 14) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 16) (a := 8) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 16) (a := 5) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 16) (a := 6) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 16) (a := 3) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 16) (a := 9) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 16) (a := 10) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 16) (a := 16) (by decide) _ _ _ _ _ _).eqTrans
    (hit 16 _ _ _ _ _ _)))))))))))

def reply3 (k : Nat) (alternate fallback : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Block.updatesAt (update k (respond k alternate fallback))) i (pair v (tagged 3 x)) g)
      (.ternary (choose hold fallback) i (pair v (tagged 3 x)) g)) :=
  (Dispatch.skip (j := 3) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 13) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 14) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 15) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 8) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 5) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 6) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 3) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 9) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 10) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 16) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 3) (a := 17) (by decide) _ _ _ _ _ _).eqTrans
    (hit 3 _ _ _ _ _ _)))))))))))))

def reply16 (k : Nat) (alternate fallback : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Block.updatesAt (update k (respond k alternate fallback))) i (pair v (tagged 16 x)) g)
      (.ternary (Resume.program k) i (pair v (tagged 16 x)) g)) :=
  (Dispatch.skip (j := 16) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 16) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 16) (a := 13) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 16) (a := 14) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 16) (a := 15) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 16) (a := 8) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 16) (a := 5) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 16) (a := 6) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 16) (a := 3) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 16) (a := 9) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 16) (a := 10) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 16) (a := 16) (by decide) _ _ _ _ _ _).eqTrans
    (hit 16 _ _ _ _ _ _))))))))))))

def execute
    (old : Proof Δ (live k init (emitAt k (send k other rest)) (update k (respond k alternate fallback))
      scanner a i table pc x log labels w shelf ctx xs cs next))
    (cell : Proof Δ (.eq x (terminal 20 (pair j l) ctx))) :
    Proof Δ (instructions k init (send k other rest) (respond k alternate fallback)
      a i log w shelf ctx xs cs j l (Decode.branch pc x w ctx xs cs log shelf)) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (emitAt k (send k other rest)) (update k (respond k alternate fallback))
  let u := Batch.Mixed.reg k pol g (.unary .succ i)
  have step := Controller.output (queued old cell)
  have first := (Proof.conjLeft step).eqTrans ((emit3 k other rest _ _ _ _).eqTrans
    ((select reset rest _ _ _ pc w xs cs log shelf cell).eqTrans
      (resetEq _ _ _ pc w xs cs log shelf cell)))
  have saved := (Proof.conjRight step).eqTrans ((reply3 k alternate fallback _ _ _ _).eqTrans
    ((select hold fallback _ _ _ pc w xs cs log shelf cell).eqTrans (holdEq _ _ _ _)))
  have second := Controller.output saved
  exact .conjIntro first (.conjIntro
    ((Proof.conjLeft second).eqTrans ((emit16 k other rest _ _ _ _).eqTrans (Block.roofEq _ _ _ _)))
    ((Proof.conjRight second).eqTrans ((reply16 k alternate fallback _ _ _ _).eqTrans
      (Resume.read k _ _ g u pc w xs cs log shelf cell))))

end Initial
end Regular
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
