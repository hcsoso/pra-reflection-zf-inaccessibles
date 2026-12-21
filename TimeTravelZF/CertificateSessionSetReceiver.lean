import TimeTravelZF.CertificateSessionSiteAgreement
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


namespace SetReceiver
open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000



open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PageGrowth (dataAt)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open CutFiles (files padSub)

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt


open TimeTravelZF.Inaccessible.Induction.Provenance renaming prior → admittedAt
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Mode (baseline)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Mode.Screen (catalog extraRow)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Numerical (chooseAt)
open TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming legacy → oldRoute, choice → rowChoice, previous → oldPrevious, direct → oldDirect
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit (specialRow boundary separateInsert separateCollect)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.SetCall (excludeInsert excludeCollect)
open TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book renaming Shapes.exclude → rejectInsert, Collection.exclude → rejectCollect

def access (k : Nat) (log z : Term n) :=
  let t := note z
  let r := refAt (fst z)
  let row := Links.target t r
  Formula.conj (Inputs.inRange log (Links.number r))
    (.conj (Travel.slot log (Links.number r) row)
    (.conj (extraRow row).neg
    (.conj (catalog row).neg
      (.imp (admittedAt (legacyGate baseline k) row) (nonzeroTerm (Annotation.left t))))))

def locate (hit : Proof Δ (Travel.slot log (Links.number (refAt (fst z)))
      (Links.target (note z) (refAt (fst z)))))
    (same : Proof Δ (compatible (sourceF (refAt (fst z))) (tagTerm 10 x)))
    (finish : Proof Δ (.imp (admittedAt (legacyGate baseline k) (Links.target (note z) (refAt (fst z))))
      (nonzeroTerm (Annotation.left (note z))))) : Proof Δ (access k log z) := by
  let row := Links.target (note z) (refAt (fst z))
  have e : Proof Δ (.eq (sourceF row) (sourceF (refAt (fst z)))) :=
    Annotation.head (Annotation.tail (.refl row))
  have hdEq := (mapOne .leftCode (mapOne .pred e)).eqTrans
    ((Proof.conjLeft (Links.weak same)).eqTrans (headEq _ _))
  exact .conjIntro (Grid.inside hit) (.conjIntro hit
    (.conjIntro (.impIntro (.impElim (.conjLeft (.conjRight (.logical (.premise .zero)))) (PRA.under _ hdEq)))
      (.conjIntro (.impIntro (.impElim (Travel.Anchor.distinct 10 11 (by decide))
        ((PRA.under _ hdEq.symmEq).eqTrans (.conjRight (.logical (.premise .zero)))))) finish)))

def ordinaryInsert
    (old : Proof Δ (Nested.Shelf.valid k N table p b log bound w ctx xs cs))
    (safe : Proof Δ (PairFilter.retained k N p b labels log))
    (deny : Proof Δ (mem ctx (Exit.neg (targetAt x)))) :
    Proof Δ (access k log (selectedKey ctx cs (targetAt x))) := by
  have call := Proof.conjLeft (Proof.conjRight (Nested.Shelf.fromContext old deny))
  have same := Proof.conjLeft (Proof.conjRight call)
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjLeft call))
  let key := selectedKey ctx cs (targetAt x)
  let A := admittedAt (legacyGate baseline k) (Links.target (note key) (refAt (fst key)))
  let B := Formula.eq (Annotation.left (note key)) .zero
  refine locate (z := key) (.conjLeft (.conjRight hit)) (Shapes.rewriteSource (.refl _) same) ?_
  refine .impIntro (.impIntro ?_)
  have shape := PRA.under B (PRA.under A same)
  have route := chooseAt baseline (k := k) (t := note key) (r := refAt (fst key)) (Δ := B :: A :: Δ)
    (.logical (.premise (.succ .zero))) assumeEq
  have no : Proof _ (boundary k (note (selectedKey ctx cs (targetAt x))) (refAt (fst (selectedKey ctx cs (targetAt x))))).neg :=
    .impIntro (separateInsert (PRA.under _ shape) (.logical (.premise .zero)))
  have neither : Proof _ (specialRow k (note (selectedKey ctx cs (targetAt x))) (refAt (fst (selectedKey ctx cs (targetAt x))))).neg :=
    .impIntro (excludeInsert (PRA.under _ shape) (.impElim (.logical (.premise .zero)) (PRA.under _ no)))
  exact rejectInsert baseline shape (oldRoute baseline (PRA.under _ (PRA.under _ safe)) (PRA.under _ (PRA.under _ hit)) assumeEq route neither)

def ordinaryCollect
    (old : Proof Δ (Nested.Shelf.valid k N table p b log bound w ctx xs cs))
    (safe : Proof Δ (PairFilter.retained k N p b labels log))
    (deny : Proof Δ (mem ctx (Exit.neg (Collection.target x)))) :
    Proof Δ (access k log (selectedKey ctx cs (Collection.target x))) := by
  have call := Proof.conjLeft (Proof.conjRight (Nested.Shelf.fromContext old deny))
  have same := Proof.conjLeft (Proof.conjRight call)
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjLeft call))
  let key := selectedKey ctx cs (Collection.target x)
  let A := admittedAt (legacyGate baseline k) (Links.target (note key) (refAt (fst key)))
  let B := Formula.eq (Annotation.left (note key)) .zero
  refine locate (z := key) (.conjLeft (.conjRight hit)) (Collection.rewriteSource (.refl _) same) ?_
  refine .impIntro (.impIntro ?_)
  have shape := PRA.under B (PRA.under A same)
  have route := chooseAt baseline (k := k) (t := note key) (r := refAt (fst key)) (Δ := B :: A :: Δ)
    (.logical (.premise (.succ .zero))) assumeEq
  have no : Proof _ (boundary k (note (selectedKey ctx cs (Collection.target x))) (refAt (fst (selectedKey ctx cs (Collection.target x))))).neg :=
    .impIntro (separateCollect (PRA.under _ shape) (.logical (.premise .zero)))
  have neither : Proof _ (specialRow k (note (selectedKey ctx cs (Collection.target x))) (refAt (fst (selectedKey ctx cs (Collection.target x))))).neg :=
    .impIntro (excludeCollect (PRA.under _ shape) (.impElim (.logical (.premise .zero)) (PRA.under _ no)))
  exact rejectCollect baseline shape (oldRoute baseline (PRA.under _ (PRA.under _ safe)) (PRA.under _ (PRA.under _ hit)) assumeEq route neither)


end SetReceiver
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