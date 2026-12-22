import TimeTravelZF.CertificateSessionApprovedMove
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
namespace ChallengeRead
open Arithmetic.Certificate.Parameter

/-- Rebuilding the archived proof writes the receiver frame into its head,
    regardless of which children are retained. -/
def ownerAt (i v f x c h y g : Term n) :
    Proof Δ (.eq (ProofTree.Context.owner (Path.Retain.rebuild i v f x c h y g)) v) := by
  let q := Path.pack i v f x c h .zero y g
  let a := Path.lookup Path.Retain.branch Path.Retain.assemble .zero (Path.addr c c .zero) q
  let b := Path.lookup Path.Retain.branch Path.Retain.assemble .one (Path.addr c c .zero) q
  have eq := (Path.runEq (Δ := Δ) Path.Retain.branch Path.Retain.assemble .zero c c q).eqTrans
    ((mapThree Path.Retain.assemble (Path.atRoot Path.Retain.branch q) (.refl a) (.refl b)).eqTrans (Path.Retain.assembleEq _ _ _))
  have hdr := (mapOne .leftCode (mapOne .pred eq)).eqTrans (headEq _ _)
  have env := Annotation.head (Annotation.tail (Annotation.tail hdr))
  have e : Proof Δ (.eq q (Path.pack i v f x c h .zero y g)) := .refl _
  exact env.eqTrans (Annotation.tail (Annotation.head e))

def headCertified
    (data : Proof Δ (ArithmeticSeed.rows k N table p b log labels tape w
      (TreeScan.push f ctx) (TreeScan.push x xs) (TreeScan.push c cs)))
    (exactOwner : Proof Δ (.eq (ProofTree.Context.owner c) w)) :
    Proof Δ (SetReply.certified k N table p b log labels w f x c) := by
  have head := Proof.conjLeft (Parametric.Checked.take (Minimum.Reply.front (Proof.conjLeft data)))
  have checks := Proof.conjLeft (Proof.conjRight data)
  have phys := Minimum.Reply.front (Proof.conjLeft checks)
  have tree := Minimum.Reply.front (Proof.conjRight checks)
  have deep := SetReply.headCheck (Proof.conjLeft (Proof.conjRight (Proof.conjRight data)))
  exact .conjIntro (Parametric.relabel exactOwner (.refl _) (.refl _) head)
    (.conjIntro (.conjIntro ((Ledger.Physical.testEq _ _ _ _).symmEq.eqTrans phys)
      ((TreeCheck.testEq _ _ _ _ _).symmEq.eqTrans tree)) deep)

def result (d₀ : Request) (k : Nat) (g s table t : Term n) :=
  let N := (History.header g).budget
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let F := fst (snd (snd (clauses t)))
  let dst := Generate.decode s
  challenge d₀ k N table dst.log dst.board (fst (papers t)) (snd (papers t))
    (note (keyAt t)) (valueAt k N args certs F) (Shelf.returnedTree k N args certs F)

def law (d₀ : Request) (k : Nat) (σ : Fin 4 → Term n) :=
  let t := σ 3
  let z := keyAt t
  Formula.imp (itemOutput k (σ 0) (σ 1) (σ 2) t)
    (.imp (boundary k (note z) (refAt (fst z)))
      (.imp (identifies d₀ (sourceF (refAt (fst z))) (Annotation.frame (note z)))
        (result d₀ k (σ 0) (σ 1) (σ 2) t)))

def proof (d₀ : Request) (k : Nat) : Proof [] (law d₀ k Term.var) := by
  let t : Term 4 := .var 3
  let g : Term 4 := .var 0
  let dst := Generate.decode (.var (n := 4) 1)
  let z := keyAt t
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let F := fst (snd (snd (clauses t)))
  let N := (History.header g).budget
  refine .impIntro (.impIntro (.impIntro ?_))
  exact extract d₀ (.logical (.premise (.succ .zero))) (.logical (.premise .zero))
    (headCertified (k := k) (N := N) (table := .var 2) (p := dst.log) (b := dst.board)
      (log := fst (papers t)) (labels := snd (papers t)) (tape := fst (localData t))
      (w := Shelf.target args certs F) (f := Shelf.source z) (ctx := savedCtx z)
      (x := valueAt k N args certs F) (xs := savedXs z)
      (c := Shelf.returnedTree k N args certs F) (cs := savedTrees (snd (snd (localData t))) z)
      (.logical (.premise (.succ (.succ .zero))))
      (ownerAt .zero (Shelf.target args certs F) (Shelf.source z) (valueAt k N args certs F)
        (Shelf.liveTree k N args certs F) .zero (Shelf.liveOwner k args certs F) F))

theorem lawSub (d₀ : Request) (k : Nat) (σ : Fin 4 → Term n) :
    (law d₀ k Term.var).subst σ = law d₀ k σ := by
  simp only [law,Formula.subst,outputSub,Term.subst]
  (subst_formulas result boundary identifies keyAt refAt sourceF Annotation.frame note)
  all_goals simp only [Generate.decode,History.header,fst,snd,Term.subst_unary,Term.subst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2} {d₀ : Request}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law d₀ k Term.var) < S.arity)
    (σ : Fin 4 → Term n) : Procedure S Δ (law d₀ k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof d₀ k) bound

end ChallengeRead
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
