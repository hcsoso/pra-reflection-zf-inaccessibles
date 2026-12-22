import TimeTravelZF.CertificateSessionCollectionItemsTarget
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
set_option pp.maxSteps 10000

namespace Collect
open Ledger.Facts (pt)
open Support.Check (which)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open TreeScan.ClosedUse (form)
open Aux.Boundary (rawQ rawAnswer graph)
variable {args vals certs origin : Term n} {fallback : Program 3}

namespace Shared
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses)

namespace Reentry
open Path.Retain


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic (rows subRows subL subR rowSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Inaccessible.Induction.Provenance.Frozen (rowArgs)
open Arithmetic.Certificate.FamilyCode renaming left → takeL, right → takeR
namespace CollectionItems
open Arithmetic.Certificate.Parameter
open TreeScan.ClosedUse (form)
variable {v₁ : Term n}

/-- Both packet guards can be read at the first returned proof, since the
    rebuilt tree names its exact receiver as owner. -/
def opponent
    (kind : Proof Δ (identifies .collection (sourceF r) (Annotation.frame t)))
    (incoming : Proof Δ (challenge .collection k N table p b log labels t x c))
    (own : Proof Δ (.eq (ProofTree.Context.owner c) (ProofTree.Context.resume t)))
    (old : Proof Δ (ArithmeticSeed.rows k N table p b log labels tape (ProofTree.Context.resume t)
      (TreeScan.push (sourceF r) ctx) (TreeScan.push x xs) (TreeScan.push c cs))) :
    Proof Δ (Loaded.valid k N table p b log labels tape (receiverFrame t x)
      (Exit.neg GraphReply.goal) (rhs (rhs x)) (rhs (lhs c))) := by
  have packet := Proof.conjRight (Proof.conjRight (Proof.conjRight old))
  have both := Proof.conjRight packet
  have first := Proof.conjLeft (Parametric.Checked.take (Minimum.Reply.front (Proof.conjLeft both)))
  have second := Proof.conjLeft (Parametric.Checked.take (Minimum.Reply.front (Proof.conjRight both)))
  have cert := Proof.conjRight (Proof.conjRight incoming)
  have archive := Proof.conjLeft cert
  refine Loaded.rename (Higher.tag 8 (unfoldAll (Δ := Δ)))
    (.conjIntro archive (.conjIntro (.conjRight cert)
      (.conjIntro (Mobile.negative (Links.formulaEq (.refl _)) archive)
      (.conjIntro (denialChecks .collection Left.ReserveCheck.packetGuard kind ?_)
        (denialChecks .collection (Check.packetGuard k) kind ?_)))))
  · exact Parametric.relabel own (.refl _) (.refl _) first
  · exact Parametric.relabel own (.refl _) (.refl _) second

def singleton (h : Proof Δ (Loaded.valid k N table p b log labels tape w f x c)) :
    Proof Δ (ArithmeticSeed.rows k N table p b log labels tape w
      (TreeScan.push f .zero) (TreeScan.push x .zero) (TreeScan.push c .zero)) := by
  have single := oneProof (x := x) (c := c) (f := f) (w := w) (labels := labels)
    (k := k) (table := table) (log := log) (N := N) (p := p) (b := b)
    (.conjIntro (.conjLeft h) (.conjLeft (.conjRight h)))
  exact .conjIntro (.conjLeft single) (.conjIntro (.conjLeft (.conjRight single))
    (.conjIntro (.conjRight (.conjRight single)) (checksForOne h)))

def extend (z : Term n)
    (old : Proof Δ (ArithmeticSeed.rows k N table p b log labels tape w ctx xs cs))
    (new : Proof Δ (Loaded.valid k N table p b (snoc log z) labels tape w f x c)) :
    Proof Δ (ArithmeticSeed.rows k N table p b (snoc log z) labels tape w
      (TreeScan.push f ctx) (TreeScan.push x xs) (TreeScan.push c cs)) := by
  have tail := Proof.conjLeft (Proof.conjRight old)
  have deep := Proof.conjRight (Proof.conjRight old)
  have guards := Proof.conjLeft (Proof.conjRight new)
  have tests := Proof.conjRight (Proof.conjRight new)
  refine .conjIntro (Shelf.insert ?_ (.conjLeft new))
    (.conjIntro (.conjIntro
      (Ledger.Physical.add (.conjLeft tail) (.conjLeft (.conjLeft guards)))
      (TreeCheck.add (.conjRight tail) (.conjRight (.conjLeft guards))))
      (.conjIntro (Deep.add (.conjLeft deep) (.conjRight guards))
        (Vault.includeHead (.conjRight deep) (.conjLeft tests)
          (.conjLeft (.conjRight tests)) (.conjRight (.conjRight tests)))))
  exact Shelf.rows (.conjLeft old) (fun hit =>
    Shelf.raiseTree (Vault.longer log z) (Nested.appendLog z hit))

end CollectionItems
end Reentry
end Shared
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
