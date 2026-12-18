import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularOutput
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
namespace Refill
variable {other alternate : Program 3} {args vals certs origin : Term n}
open Seal.Regular.Gate (firstRep)
open Seal.Regular (question depsCtx stash goal)

def decider (k : Nat) (fallback : Program 3) := switchAt 16 (Output.program k) fallback

def onOffer (k : Nat) (alternate fallback : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Block.updatesAt (update k (Regular.next alternate (decider k fallback)))) i (pair v (tagged 15 x)) g)
      (.ternary (Output.program k) i (pair v (tagged 15 x)) g)) :=
  (Dispatch.skip (j := 15) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 15) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 15) (a := 13) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 15) (a := 14) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 15) (a := 15) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 15) (a := 8) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 15) (a := 5) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 15) (a := 6) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 15) (a := 3) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 15) (a := 9) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 15) (a := 10) (by decide) _ _ _ _ _ _).eqTrans
    (hit 15 _ _ _ _ _ _)))))))))))

def queued (k : Nat) (init : Program 1) (other rest alternate fallback : Program 3)
    (a i log shelf args certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let emit := emitAt k (program k other (roof rest))
  let decide := update k (Regular.next alternate (decider k fallback))
  let pol := Block.policyAt k init emit decide
  let j := Term.unary .succ (.unary .succ i)
  Formula.eq (Block.queued k init emit decide g (.unary .succ j))
    (Output.resume k g (Batch.Mixed.reg k pol g j) args certs f log shelf origin)

def dispatch
    (ins : Proof Δ (Synthesis.inputs k init (program k other (roof rest)) (Regular.next alternate (decider k fallback))
      a i table log labels w shelf args vals certs f))
    (h : Proof Δ (pending k init (program k other (roof rest)) (Regular.next alternate (decider k fallback)) scanner
      a i table log labels w shelf args certs f origin))
    (reg : Proof Δ (Transfer.Dest.regular (note (selectedKey args certs f))
      (refAt (fst (selectedKey args certs f))))) :
    Proof Δ (.conj (nextDraw k init other rest alternate (decider k fallback) scanner a i table log labels shelf)
      (.conj (historyAt k init other rest alternate (decider k fallback) scanner a i table log labels shelf args certs f)
        (.conj (restartAt k init other rest alternate (decider k fallback) a i table log labels shelf args certs f)
          (queued k init other rest alternate fallback a i log shelf args certs f origin)))) := by
  have result := restart ins h reg
  have st := stage ins h reg
  have output := Proof.conjRight (Controller.output (Proof.conjRight st))
  have cmd := output.eqTrans ((onOffer k alternate fallback _ _ _ _).eqTrans
    (Output.read _ _ _ _ _ _ _ _ _ _ _ _))
  exact .conjIntro (.conjLeft result) (.conjIntro (.conjLeft (.conjRight result))
    (.conjIntro (.conjRight (.conjRight result)) cmd))

def dispatchLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels w shelf args vals certs f origin : Term n) :=
  let z := selectedKey args certs f
  Formula.imp (Synthesis.inputs k init (program k other (roof rest)) (next alternate (decider k fallback)) a i table log labels w shelf args vals certs f)
    (.imp (pending k init (program k other (roof rest)) (next alternate (decider k fallback)) scanner a i table log labels w shelf args certs f origin)
      (.imp (Transfer.Dest.regular (note z) (refAt (fst z))) (.conj (nextDraw k init other rest alternate (decider k fallback) scanner a i table log labels shelf)
        (.conj (historyAt k init other rest alternate (decider k fallback) scanner a i table log labels shelf args certs f)
        (.conj (restartAt k init other rest alternate (decider k fallback) a i table log labels shelf args certs f)
          (queued k init other rest alternate fallback a i log shelf args certs f origin))))))

def dispatchProof (a i table log labels w shelf args vals certs f origin : Term n) :
    Proof Δ (dispatchLaw k init other rest alternate fallback scanner a i table log labels w shelf args vals certs f origin) := by
  exact .impIntro (.impIntro (.impIntro (dispatch (w := w) (vals := vals) (origin := origin)
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

def dispatchInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (dispatchLaw k init other rest alternate fallback scanner (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact dispatchProof _ _ _ _ _ _ _ _ _ _ _ _

end Refill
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
