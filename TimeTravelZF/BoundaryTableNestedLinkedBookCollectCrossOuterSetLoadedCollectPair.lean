import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectSeed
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

namespace Cross
namespace Vault
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Support.Check (rep)
open Collection.Service (modeCode modeEq)
variable {args vals certs origin : Term n} {other alternate : Program 3}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open Shelf (liveTree returnedTree)
open Support.Check.Scope (argsOf bodyOf)
open Support.Check (chosen)
variable {tape : Term n} {ρ : Program 2}
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (returned)
open Annotation (consEq)
open Store (frameOf)
open Reindex

namespace Outer
namespace SetBirth
open Answer.Queue (decision)
open Branch (atBranch)
open Ledger
open Travel (snoc)
variable {next : Term n}

open Numeric
open Forward (tickets)
open Theory.Compile.TowerReplay (rules)

namespace Loaded
namespace Permit
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
set_option maxHeartbeats 900000
set_option pp.maxSteps 220

namespace Collect
open Ledger.Facts (pt)
open Support.Check (which)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

def adjustDot (ej : Proof Δ (.eq i j)) (er : Proof Δ (.eq y r)) (eh : Proof Δ (.eq t h))
    (old : Proof Δ (Pages.dotAt k b N j r h .one)) :
    Proof Δ (Pages.dotAt k b N i y t .one) :=
  (mapTwo (Machine.ordinary k) (.refl _) er).eqTrans
    (old.eqTrans (mapOne .succ (mapTwo .pairCode ej.symmEq (mapTwo .pairCode (.refl _)
      (mapTwo .pairCode eh.symmEq (mapTwo .pairCode (.refl _) (mapOne Lists.indices er.symmEq)))))))

def adjustPair (ea : Proof Δ (.eq x a)) (ej : Proof Δ (.eq i j))
    (er : Proof Δ (.eq y r)) (eq : Proof Δ (.eq z q)) (eh : Proof Δ (.eq t h))
    (old : Proof Δ (reservePair k N b a j r q h)) :
    Proof Δ (reservePair k N b x i y z t) := by
  have first := Proof.conjRight old
  have second := Proof.conjRight first
  have rows := Proof.conjRight second
  exact .conjIntro (replaceBound (.refl _) (mapOne .succ ea.symmEq) (.conjLeft old))
    (.conjIntro (adjustDot ej er eh (.conjLeft first))
    (.conjIntro (adjustDot ej eq (mapOne .succ eh) (.conjLeft second))
    (.conjIntro ((mapTwo Lists.member (.refl _) (mapTwo .pairCode er eq)).eqTrans (.conjLeft rows))
      ((mapTwo Lists.member (.refl _) (mapTwo .pairCode ea er)).eqTrans (.conjRight rows)))))

/-- The tick is recovered from the first reserve dot. No tick is
encoded in the numerical component of the object environment. -/
def recoverClock (h₀ : Proof Δ (reservePair k N b a j r q h)) :
    Proof Δ (.eq (Return.tick (Command.atDot k b r)) h) :=
  (mapOne Machine.Trip.tick (Command.readDot (.refl _) (.refl _) (Proof.conjLeft (Proof.conjRight h₀)))).eqTrans
    (Reserve.stamp _ _ _ _)

def makeReserve
    (fuel : Proof Δ (Internal.lower (Frame.fuel b) .one))
    (len : Proof Δ (Inputs.inRange (Env.obj w) (.numeral 3)))
    (slot₀ : Proof Δ (slotBound k j))
    (first : Proof Δ (.eq (pt w .zero) q))
    (third : Proof Δ (.eq (pt w (.numeral 2)) a))
    (fourth : Proof Δ (.eq (pt w (.numeral 3)) j))
    (next₀ : Proof Δ (.eq q (.unary .succ r)))
    (live : Proof Δ (Env.live r (tl (Env.obj w))))
    (pair₀ : Proof Δ (reservePair k N b a j r q h)) :
    Proof Δ (reserve k N b w) := by
  have ge := first.eqTrans next₀
  have prev := (mapOne .pred ge).eqTrans (predSucc _)
  have tick := (mapOne Machine.Trip.tick
    (mapOne .pred (mapTwo (Machine.ordinary k) (Proof.refl b) prev))).eqTrans (recoverClock pair₀)
  exact .conjIntro fuel (.conjIntro len
    (.conjIntro (replaceBound (.refl _) (mapOne .succ fourth.symmEq) slot₀)
    (.conjIntro (ge.eqTrans (mapOne .succ prev.symmEq))
    (.conjIntro (replaceBound prev.symmEq (.refl _) live)
      (adjustPair third fourth prev first tick pair₀)))))

def changeReserve (e : Proof Δ (.eq (Env.obj w) (Env.obj y))) (old : Proof Δ (reserve k N b y)) :
    Proof Δ (reserve k N b w) := by
  have tail := Proof.conjRight old
  have data := Proof.conjRight tail
  have keys := Proof.conjRight data
  have values₀ := Proof.conjRight keys
  exact makeReserve (.conjLeft old) (replaceBound (mapOne Lists.size e).symmEq (.refl _) (.conjLeft tail))
    (.conjLeft data) (mapTwo getDefault e (.refl _)) (mapTwo getDefault e (.refl _))
    (mapTwo getDefault e (.refl _)) (.conjLeft keys)
    (replaceBound (.refl _) (mapOne .succ (Env.peakMap (mapOne .rightCode (mapOne .pred e))).symmEq)
      (.conjLeft values₀)) (.conjRight values₀)

def changeDomain (e : Proof Δ (.eq (Env.obj w) (Env.obj y))) (old : Proof Δ (domain k b y)) :
    Proof Δ (domain k b w) := by
  have ea := mapTwo getDefault e (Proof.refl .zero)
  have ej := mapTwo getDefault e (Proof.refl .one)
  have tail := Proof.conjRight old
  have data := Proof.conjRight tail
  have board := Proof.conjRight data
  exact .conjIntro (.conjLeft old) (.conjIntro (replaceBound (mapOne Lists.size e).symmEq (.refl _) (.conjLeft tail))
    (.conjIntro (replaceBound (.refl _) (mapOne .succ ej.symmEq) (.conjLeft data))
    (.conjIntro (replaceBound (.refl _) (mapOne .succ ea.symmEq) (.conjLeft board))
      ((mapTwo Lists.member (.refl _) (mapTwo .pairCode ea ej)).eqTrans (.conjRight board)))))

end Collect

end Permit
end Loaded
end SetBirth
end Outer
end Vault
end Cross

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
