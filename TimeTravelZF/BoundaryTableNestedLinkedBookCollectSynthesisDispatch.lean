import TimeTravelZF.BoundaryTableNestedLinkedBookCollectSynthesisReturn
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

namespace Synthesis
open Shelf (liveTree returnedTree)
open Minimum.Reply (indexOf)
variable {args vals certs next origin : Term n}

def request (args certs f log shelf origin : Term n) :=
  let call := Control.callState args certs f log shelf
  Path.pick (Annotation.left (note (selectedKey args certs f))) (waiting call origin) call

def dispatch
    (pre : Proof Δ (live k init (Service.emitAt k rest) (Service.update k fallback) scanner
      a i table pc x log labels w shelf ctx xs cs next))
    (ins : Proof Δ (inputs k init rest fallback a i table log labels w shelf args vals certs f))
    (cmd : Proof Δ (.eq next (request args certs f log shelf origin))) :
    Proof Δ (outcome k init rest fallback scanner a i table log labels w shelf args certs f origin) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  let z := selectedKey args certs f
  let A := Formula.eq (Annotation.left (note z)) .zero
  let c := returnedTree k (header g).budget args certs f
  have nz : Proof (A.neg :: Δ) A.neg := .logical (.premise .zero)
  have cmd₁ := (PRA.under A.neg cmd).eqTrans
    ((mapThree .ifZero (.impElim (zeroCases _) nz) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
  have resumed := ordinary (PRA.under A.neg pre) (PRA.under A.neg ins) cmd₁ nz
  have zero : Proof (A :: Δ) A := assumeEq
  have cmd₀ := (PRA.under A cmd).eqTrans
    ((mapThree .ifZero zero (.refl _) (.refl _)).eqTrans (zeroBranch _ _))
  have ready₀ := Proof.conjLeft (PRA.under A ins)
  have rows := Proof.conjLeft ready₀
  have chk := Proof.conjLeft (Proof.conjRight ready₀)
  have data := Proof.conjRight (PRA.under A ins)
  have old := Proof.conjIntro (Proof.conjLeft data) (Proof.conjRight (Proof.conjRight ready₀))
  have neg := Proof.conjLeft (Proof.conjRight data)
  have pos := Proof.conjRight (Proof.conjRight data)
  have h := Service.run (PRA.under A pre) rows chk neg pos zero cmd₀
  have landed := Proof.conjLeft h
  have matched := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight landed))))
  have cert := ArithmeticReturn.deliver (policy := pol) (g := g) (i := i) rows old neg pos (.conjLeft landed) matched
  have tree := Proof.conjLeft (Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight h))))
  have top := Minimum.Reply.front (Proof.conjRight cert)
  have ok : Proof (A :: Δ) (Deep.ok c) := (Deep.testEq _ _ _).symmEq.eqTrans top
  have em : Proof Δ (.imp A.neg A.neg) := .impIntro (.logical (.premise .zero))
  refine .conjIntro ?_ (.conjIntro (casesOf (P := A) (Q := A.neg) em cert (.conjRight resumed))
    (.conjIntro (.impIntro (.conjIntro h (.impIntro ?_))) (.impIntro (.conjLeft resumed))))
  · exact casesOf (P := A) (Q := A.neg) em (.conjLeft (.conjLeft landed))
      (.conjLeft (.conjLeft (.conjLeft (.conjLeft (.conjLeft resumed)))))
  · exact ArithmeticReturn.strict Minimum.Gate.catalog (t := note z) (r := refAt (fst z))
      (.logical (.premise .zero)) (PRA.under _ tree) (PRA.under _ ok)

end Synthesis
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
