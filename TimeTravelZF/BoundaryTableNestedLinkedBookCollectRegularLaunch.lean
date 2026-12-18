import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularOffer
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
namespace Offer
open Seal.Regular (goal question depsCtx stash)
open Refill (pairTrees witness argument)
variable {origin : Term n}

def outcome (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels shelf X y d c m origin : Term n) :=
  let g := SourceBudget.input k a
  let emit := emitAt k rest
  let decide := update k fallback
  let pol := Block.policyAt k init emit decide
  let src := Batch.Mixed.now k pol g i
  let j := Term.unary .succ i
  let N := (header g).budget
  let w := Seal.Regular.frame X y
  let nextLog := Cutting.extended k N .zero question .zero log w (stash d m) depsCtx src
  let tree := Cutting.cert k N .zero question .zero log w (stash d m) depsCtx src
  let stack := Travel.snoc shelf (pairTrees X y d c m)
  Synthesis.outcome k init rest fallback scanner a j table nextLog (padLabels labels 2) w stack
    (TreeScan.push goal depsCtx) (TreeScan.push (Refill.witness w y m
      (Cutting.value k N .zero .zero w (stash d m) src) tree) (pairTrees X y d c m)) goal origin

def launch
    (old : Proof Δ (entry k init rest fallback scanner a i table log labels shelf X y d c m))
    (cmd : Proof Δ (Batch.Mixed.atPair k (Block.policyAt k init (emitAt k rest) (update k fallback))
      (SourceBudget.input k a) i))
    (queue : let g := SourceBudget.input k a
             let pol := Block.policyAt k init (emitAt k rest) (update k fallback)
             Proof Δ (.eq (Block.queued k init (emitAt k rest) (update k fallback) g (.unary .succ i))
               (command k (header g).budget log shelf X y d c m origin (Batch.Mixed.now k pol g i)))) :
    Proof Δ (outcome k init rest fallback scanner a i table log labels shelf X y d c m origin) := by
  have ready := prepare old cmd
  have info := Proof.conjRight ready
  have cont := Proof.conjRight info
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (emitAt k rest) (update k fallback)
  exact Synthesis.dispatchArmed (next := command k (header g).budget log shelf X y d c m origin
    (Batch.Mixed.now k pol g i))
    (.conjIntro (.conjLeft ready) (.conjIntro (.conjLeft info) (.conjIntro (.conjLeft cont) queue)))
    (.conjRight cont) (.refl _)

def launchLaw (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels shelf X y d c m origin : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (emitAt k rest) (update k fallback)
  Formula.imp (entry k init rest fallback scanner a i table log labels shelf X y d c m)
    (.imp (Batch.Mixed.atPair k pol g i)
      (.imp (.eq (Block.queued k init (emitAt k rest) (update k fallback) g (.unary .succ i))
        (command k (header g).budget log shelf X y d c m origin (Batch.Mixed.now k pol g i)))
        (outcome k init rest fallback scanner a i table log labels shelf X y d c m origin)))

def launchProof (a i table log labels shelf X y d c m origin : Term n) :
    Proof Δ (launchLaw k init rest fallback scanner a i table log labels shelf X y d c m origin) :=
  .impIntro (.impIntro (.impIntro (launch (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

def launchInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (launchLaw k init rest fallback scanner (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact launchProof _ _ _ _ _ _ _ _ _ _ _ _

end Offer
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
