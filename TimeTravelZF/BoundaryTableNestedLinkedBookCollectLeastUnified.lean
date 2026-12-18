import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastSites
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
namespace Drawing
namespace Route
open Travel.Funding (terminal)
variable {other alternate fallback : Program 3} {next : Term n}

namespace Unified
open TreeScan.Library (startAt address)
open TreeScan.Library.Encode (exactAddress presentAt)
open Source.Quote (form)
open Inputs.Archive.Links (memberBridge)
variable {o m₀ siteId : Nat} {path : List Bool} {A₀ : Aux.F} {term₀ : Aux.Num}

def fire {A : Aux.F} {t : Aux.Num} (lt : siteId < 13)
    (h : Reach (startAt siteId) path ⟨.least A t,o,m₀,Γ⟩)
    (old : Proof Δ (live k init (emitAt k (send k other rest)) (update k (respond k alternate fallback))
      scanner a i table pc x log labels w shelf ctx xs cs next))
    (deep : Proof Δ (ArithmeticReturn.checks log shelf ctx xs cs))
    (addressEq : Proof Δ (.eq x (TreeScan.Library.address (siteId,path)))) :
    Proof Δ (launched k init (send k other rest) (respond k alternate fallback) scanner A t
      a i table labels log shelf w ctx xs cs (Decode.branch pc x w ctx xs cs log shelf)) := by
  have state := Proof.conjLeft old
  have site := Proof.conjLeft (Proof.conjRight state)
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight state))
  have checks := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have entry := Proof.conjLeft (Proof.conjRight site)
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight data))
  have valid := h.valid (TreeScan.Library.fixedValid _ lt)
  have ok := valid.2
  simp only [Aux.Tree.check,Bool.and_eq_true,Aux.containsAt_iff] at ok
  have checked := Proof.conjLeft (TreeScan.recover (Proof.conjRight (Proof.conjRight (Proof.conjRight data))))
  have same := ((TreeScan.ctxMap addressEq).eqTrans (TreeScan.Library.Encode.context h)).symmEq.eqTrans checked
  have present := TreeScan.Library.Encode.ident (Δ := Δ) (form (A.instN t))
  have absent := TreeScan.Library.Encode.tag (Δ := Δ) 8 (Minimum.goalEq A)
  have yes := memberBridge (presentAt same ok.1.2 present)
  have no := memberBridge (presentAt same ok.2 absent)
  have cur := Proof.conjLeft (Proof.conjLeft state)
  have safe := Proof.conjRight (Proof.conjRight (Proof.conjRight cur))
  have credit := originalCost rows safe no
  have args := TreeScan.Library.Encode.join
    (TreeScan.Library.Encode.join (TreeScan.Library.Encode.ident (form A)) (TreeScan.Library.Encode.ident (num t)))
    (TreeScan.Library.Encode.join present (TreeScan.Library.Encode.ident (form (Aux.leastNumber A).neg)))
  have shape := TreeScan.Library.Encode.cell 0 (TreeScan.Library.Encode.tag 26 args) same
    TreeScan.Library.Encode.zero TreeScan.Library.Encode.zero
  have cell := addressEq.eqTrans ((exactAddress h).eqTrans shape)
  refine launch (Minimum.Gate.contains lt h) t ?_ (execute (contains lt h) old cell)
  exact .conjIntro (.conjIntro (.conjLeft state) (.conjLeft (.conjRight old)))
    (.conjIntro (.conjIntro rows (.conjIntro checks (.conjRight deep)))
      (.conjIntro (.conjLeft deep) (.conjIntro yes (.conjIntro no
        (.conjIntro (.conjLeft entry) (.conjIntro (.conjLeft data)
          (.conjIntro credit (.conjIntro (Ordinary.live entry) grade))))))))

def fireLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (siteId : Nat) (path : List Bool) (A : Aux.F) (t : Aux.Num)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  Formula.imp (live k init (emitAt k (send k other rest)) (update k (respond k alternate fallback))
      scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (ArithmeticReturn.checks log shelf ctx xs cs)
    (.imp (.eq x (TreeScan.Library.address (siteId,path)))
      (launched k init (send k other rest) (respond k alternate fallback) scanner A t
        a i table labels log shelf w ctx xs cs (Decode.branch pc x w ctx xs cs log shelf))))

def fireInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (lt : siteId < 13) (h : Reach (startAt siteId) path ⟨.least A₀ term₀,o,m₀,Γ⟩) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (fireLaw k init other rest alternate fallback scanner siteId path A₀ term₀ (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  unfold fireLaw
  repeat apply Proof.impIntro
  exact fire lt h (next := .var 0) (pc := .var 9) (x := .var 8)
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end Unified
end Route
end Drawing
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
