import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastRouting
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
variable {other alternate fallback : Program 3} {args certs origin : Term n}

def send (k : Nat) (P other rest : Program 3) :=
  Regular.program k (switch (emitSelected k P) other) rest

def respond (k : Nat) (P alternate fallback : Program 3) :=
  Regular.next (switch (updateSelected k P) alternate) fallback

def route {P : Program 3}
    (h : Proof Δ (.eq (Block.queued k init (emitAt k (send k P other rest))
      (update k (respond k P alternate fallback)) g i) (request u args certs f log shelf origin)))
    (mode₂ : Proof Δ (.eq (mode (note (selectedKey args certs f))) (.numeral 2))) :
    let E := send k P other rest
    let D := respond k P alternate fallback
    let pol := Block.policyAt k init (emitAt k E) (update k D)
    let v := Batch.Mixed.reg k pol g i
    let q := request u args certs f log shelf origin
    Proof Δ (Redirect.outputs k init E D (via k init E D P) g i (.ternary P i (pair v q) g)) := by
  let E := send k P other rest
  let D := respond k P alternate fallback
  let pol := Block.policyAt k init (emitAt k E) (update k D)
  let v := Batch.Mixed.reg k pol g i
  let r := Batch.Mixed.reg k pol g (.unary .succ i)
  let q := request u args certs f log shelf origin
  have tag := (modeEq u args certs f log shelf origin).eqTrans mode₂
  have out := Controller.output h
  have act := (Proof.conjLeft out).eqTrans ((Regular.trigger k (switch (emitSelected k P) other) rest _ _ _ _).eqTrans
    ((Regular.skip (d := 0) (Regular.resetAt k) (switch (emitSelected k P) other) i v g tag).eqTrans
      ((hitTwo _ _ _ _ _ tag).eqTrans (emitEq k P i v q g))))
  have next := (Proof.conjRight out).eqTrans ((Regular.route k (switch (updateSelected k P) alternate) fallback _ _ _ _).eqTrans
    ((Regular.skip (d := 0) Regular.retain (switch (updateSelected k P) alternate) (pair i v) r g tag).eqTrans
      ((hitTwo _ _ _ _ _ tag).eqTrans (afterEq k P i v r q g))))
  exact .conjIntro (viaEq P h) (.conjIntro act next)

def arm {P : Program 3}
    (h : Proof Δ (pending k init (send k P other rest) (respond k P alternate fallback) scanner
      a i table log labels w shelf args certs f origin))
    (mode₂ : Proof Δ (.eq (mode (note (selectedKey args certs f))) (.numeral 2))) :
    let E := send k P other rest
    let D := respond k P alternate fallback
    let pol := Block.policyAt k init (emitAt k E) (update k D)
    let g := SourceBudget.input k a
    let j := Term.unary .succ i
    let v := Batch.Mixed.reg k pol g j
    let q := request v args certs f log shelf origin
    Proof Δ (Redirected.armed k init E D scanner (via k init E D P) a j table log labels shelf
      (.ternary P j (pair v q) g)) := by
  have landed := Proof.conjLeft h
  have done := Proof.conjLeft landed
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight done))))
  have grade := replaceBound eq.symmEq (.refl _) (withinSelf .one)
  have data := Proof.conjRight landed
  have q := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight h)))
  exact .conjIntro (.conjLeft data) (.conjIntro (.conjLeft (.conjRight data))
    (.conjIntro grade (route (P := P) (other := other) (alternate := alternate)
      (rest := rest) (fallback := fallback) q mode₂)))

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
