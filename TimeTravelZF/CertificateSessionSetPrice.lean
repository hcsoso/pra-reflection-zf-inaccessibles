import TimeTravelZF.CertificateSessionSetThaw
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


namespace SetPrice
open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000



open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PageGrowth (dataAt)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open CutFiles (files padSub)

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt


open Support.Check.Origin (insertGrades unbind openNeg colHole collectionGrades collectionKey)

def price (old : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (deny : Proof Δ (Travel.mem ctx (Exit.neg f)))
    (live : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey ctx cs f))))) :
    Proof Δ (Internal.lower N (required f)) := by
  have call := Proof.conjLeft (Proof.conjRight (Shelf.fromContext old deny))
  have same := Proof.conjRight (Proof.conjLeft (Proof.conjRight call))
  have req := Proof.conjRight (Proof.conjRight (Proof.conjLeft (Proof.conjLeft call)))
  have record := Proof.impElim (Proof.conjLeft req) live
  exact replaceBound (.refl _) (mapOne .succ same)
    (.conjLeft (.conjRight (.conjRight (.conjRight record))))

def insertion (N x ctx cs : Term n) :=
  let z := Selected.keyAt x ctx cs
  let c := bodyArg x
  Formula.conj (prices N c)
    (.conj (Active.budget (amountAt z) c) (Selected.paidAt N z c))

def insert (rows : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (env : Proof Δ (Env.live (width k b) (Env.obj w)))
    (keys : Proof Δ (Source.keysAt w ctx (firstArg x) (secondArg x) (bodyArg x)))
    (live : Proof Δ (nonzeroTerm (Annotation.left (note (Selected.keyAt x ctx cs))))) :
    Proof Δ (insertion N x ctx cs) := by
  let z := Selected.keyAt x ctx cs
  have deny := Proof.conjRight (Proof.conjRight (Proof.conjRight keys))
  have pay := price rows deny live
  have link := Selected.funds rows deny
  have rates := Active.budgetOf (.conjIntro env (.conjLeft keys)) (Proof.conjRight link)
  refine .conjIntro ?_ (.conjIntro rates (.conjIntro (strictCap N z (.conjLeft rates))
    (strictCap N z (.conjLeft (.conjRight rates)))))
  have eq := Support.Check.Origin.insertKey (Δ := Δ) (firstArg x) (secondArg x) (bodyArg x)
  have top := replaceBound (.refl _) (mapOne gradeCode eq) (withinSelf _)
  have parts := Support.Check.Origin.second (Support.Check.Origin.second (unbind top))
  have L := openNeg (Support.Check.Origin.first parts)
  have R := openNeg (Support.Check.Origin.second parts)
  have matrix := Proof.conjRight (Proof.conjRight (insertGrades pay))
  exact .conjIntro (extendBound pay (incBound L))
    (.conjIntro (extendBound pay (incBound R))
      (Support.Check.Origin.Weight.credit TriggerKeys.keepFirst (.conjLeft keys) matrix))


def collect (old : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (info : Proof Δ (Collection.facts w ctx x))
    (live : Proof Δ (nonzeroTerm (Annotation.left (note (Collection.ticket x ctx cs))))) :
    Proof Δ (Collection.funded k N p b x ctx cs) := by
  have deny := Proof.conjRight (Proof.conjRight info)
  have link := Selected.funds old deny
  have cap := strictCap N (Collection.ticket x ctx cs) (Proof.conjRight link)
  have top := replaceBound (.refl _) (mapOne gradeCode
    (collectionKey (Δ := Δ) (firstArg x) (matrixAt x))) (withinSelf _)
  have hole := openNeg (unbind top)
  have matrix := Proof.conjRight (collectionGrades cap)
  have cost := Support.Check.Origin.Weight.credit TriggerKeys.swapFirst
    (Proof.conjLeft (Proof.conjRight info)) matrix
  exact .conjIntro (.conjLeft link) (.conjIntro (price old deny live)
    (.conjIntro (.conjRight link) (.conjIntro cap (.conjIntro (extendBound cap (incBound hole)) cost))))


end SetPrice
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