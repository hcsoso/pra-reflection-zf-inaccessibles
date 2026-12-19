import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectSelect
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

variable {alternate : Program 3} {origin : Term n}

def roofDriver (k : Nat) (rest : Program 3) :=
  Service.emitAt k (Collect.LocalPair.sendLocal k rest)

def issueFromQueue (k : Nat) (init : Program 1) (rest decide : Program 3)
    (i g z ctx cs f log shelf origin r : Term n)
    (queue : Proof Δ (.eq (Block.queued k init (roofDriver k rest) decide g i)
      (Service.request z ctx cs f log shelf origin)))
    (id₀ : Proof Δ (identifies .roofs (sourceF r) (Annotation.frame (note (selectedKey ctx cs f))))) :
    Proof Δ (Batch.Mixed.atLocalRoof k (Block.policyAt k init (roofDriver k rest) decide) g i
      (index (note (selectedKey ctx cs f)))) := by
  let v := Batch.Mixed.reg k (Block.policyAt k init (roofDriver k rest) decide) g i
  let other := Collect.LocalPair.dispatchAt k (Driver.dispatch k)
  have tag := (mapOne .leftCode (mapOne .pred (Proof.conjLeft id₀))).eqTrans (headEq _ _)
  have mode := (Service.modeEq z ctx cs f log shelf origin).eqTrans (Service.large tag)
  have out := Proof.conjLeft (Controller.output queue)
  have first := out.eqTrans (Service.Regular.trigger k (Call.minEmit k other)
    (Service.Regular.Refill.roof (Collect.LocalPair.plainTicket rest)) _ _ _ _)
  have skip := first.eqTrans (Service.Regular.skip (d := 4) (Service.Regular.resetAt k)
    (Call.minEmit k other) i v g mode)
  exact (skip.eqTrans (Service.Least.Routing.skipTwo (d := 3) _ _ _ _ _ mode)).eqTrans
    (sendRoof (r := r) (z := z) (log := log) (shelf := shelf) (origin := origin)
      k (route 8 Collect.LocalPair.ticket (route 9 (Cutting.ticket k) (Driver.dispatch k))) i v g id₀)

def carryLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table log labels tape w shelf ctx xs cs z args certs f origin x u : Term n) :=
  let g := SourceBudget.input k a
  let run := roofDriver k rest
  let pol := Block.policyAt k init run decide
  let src := Batch.Mixed.now k pol g i
  let t := note (selectedKey args certs f)
  let j := Env.get (Merge.translated k u (Env.obj (Annotation.frame t))) .zero
  Formula.imp (packedRows k init run decide scanner a i table log labels tape w shelf ctx xs cs)
    (.imp (.eq (Block.queued k init run decide g i) (Service.request z args certs f log shelf origin))
    (.imp (boundary k t (refAt (fst (selectedKey args certs f))))
    (.imp (identifies .roofs (sourceF (refAt (fst (selectedKey args certs f)))) (Annotation.frame t))
    (.imp (nonzeroTerm (Frame.fuel src.board))
    (.imp (mem (down src.board) (pair x j))
      (.conj (effect k pol a i x t)
        (packedRows k init run decide scanner a (.unary .succ i) table log
          (padLabels labels 1) (padLabels tape 1) w shelf ctx xs cs)))))))

def drive (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table log labels tape w shelf ctx xs cs z args certs f origin x u : Term n) :
    Proof Δ (carryLaw k init rest decide scanner a i table log labels tape w shelf ctx xs cs z args certs f origin x u) := by
  unfold carryLaw
  dsimp only
  repeat apply Proof.impIntro
  refine .conjIntro (execute (r := refAt (fst (selectedKey args certs f))) ?_ ?_ (.logical (.premise (.succ .zero)))
    (.logical (.premise (.succ (.succ (.succ .zero))))) ?_) (.conjRight
      (carry (q := index (note (selectedKey args certs f)))
        (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
        (slot (r := refAt (fst (selectedKey args certs f))) (.logical (.premise (.succ (.succ (.succ .zero))))))
        ?_ (.logical (.premise (.succ .zero)))))
  · exact .conjLeft (.conjLeft (.conjLeft (.conjLeft
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  · exact issueFromQueue k init rest decide i _ z args certs f log shelf origin (refAt (fst (selectedKey args certs f)))
      (.logical (.premise (.succ (.succ (.succ (.succ .zero)))))) (.logical (.premise (.succ (.succ .zero))))
  · refine afterCopy u (Zone.ordered (policy := Block.policyAt k init (roofDriver k rest) decide)
      (a := a) (i := i) ?_) (.logical (.premise .zero)) (r := refAt (fst (selectedKey args certs f)))
      (.logical (.premise (.succ (.succ (.succ .zero)))))
    exact .conjLeft (.conjLeft (.conjLeft (.conjLeft
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  · exact issueFromQueue k init rest decide i _ z args certs f log shelf origin (refAt (fst (selectedKey args certs f)))
      (.logical (.premise (.succ (.succ (.succ (.succ .zero)))))) (.logical (.premise (.succ (.succ .zero))))

def driveInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (carryLaw k init rest decide scanner
      (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact drive k init rest decide scanner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
