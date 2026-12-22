import TimeTravelZF.CertificateSessionMinimumSeedPriorZero
import TimeTravelZF.CertificateSessionMinimumSeedLegalPriceLaw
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
open ClosedUse (form)
open Transfer.Dest (pushService)
set_option maxHeartbeats 540000
set_option pp.maxSteps 210

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf fieldsAt)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate, direct → oldDirect
open Inaccessible.Induction Inaccessible.Induction.Provenance Restart.Cutoff.Guarded
open Arithmetic.Certificate.Uniform.Fields (SeedInput.oldLog)
open Transfer.Dest (checkEq)
namespace InitialProof

def claim (k : Nat) (x : Term n) :=
  Formula.conj (Mode.Screen.catalog x).neg (Provenance.prior (legacyGate Mode.baseline k) x)

def test (k : Nat) : Formula 1 := claim k (.var 0)

theorem readTest (k : Nat) (x : Term n) : Stored.check (test k) x = claim k x := by
  simp only [Stored.check,test,claim,Mode.Screen.catalog,Mode.tag,Store.frameOf,fst,snd,sourceF,hd,
    Provenance.prior,Formula.neg,Formula.subst,Term.subst_unary,Term.subst_binary,
    Term.subst_zero,Term.subst_one,numberSubst,Term.subst]

def absent {m : Nat} (large : 5 < m) (r : Term n)
    (tag : Proof Δ (.eq (fst (Annotation.frame t)) (tagTerm m .zero))) :
    Proof Δ (Mode.Screen.catalog (Links.target t r)).neg := by
  let A := Mode.Screen.catalog (Links.target t r)
  have e := (mapOne .leftCode (Proof.conjLeft (fieldsAt (Δ := Δ) (t := t) (r := r) (.refl _)))).eqTrans tag
  have z : Proof (A :: Δ) (.eq (tagTerm m .zero) (.numeral 2)) :=
    (PRA.under A e.symmEq).eqTrans (.conjLeft (.logical (.premise .zero)))
  have h := Arithmetic.Certificate.Assembly.leftBound (Δ := A :: Δ) (.numeral m) .zero
  have p := replaceBound z (.refl _) h
  exact .impIntro (Arithmetic.Certificate.AnswerCode.Route.Enumeration.impossible
    (Raise.numeralLe _ _ (by omega : 2 ≤ m)) p)

def install (q : Request) {i₀ : Nat} (lt : i₀ < k)
    (N x z u a d y : Term n)
    (live : Proof Δ (nonzeroTerm (Frame.fuel u)))
    (price : Proof Δ (Internal.lower N (required (form q.body)))) :
    Proof Δ (Stored.valid (test k) log) →
    Proof Δ (Stored.valid (test k)
      (logged (q.index+1) k N x z u a d log (extend y i₀) (form q.body))) := by
  intro prev
  let t := stamp (q.index+1) k N x z u a d (extend y i₀)
  let r := reference log (form q.body) .zero .zero .zero
  have pivot := Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t))))))
  have counter₀ := Annotation.tail pivot
  have left := Annotation.tail counter₀
  have env := Annotation.tail left
  have fr := Annotation.head env
  have tag := (mapOne .leftCode fr).eqTrans (pairFields.left _ _)
  have src := sourceEq (Δ := Δ) log (form q.body) .zero .zero .zero
  have data := Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) r))
  have rest := Annotation.tail data
  have page := Annotation.head (Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t))))))
  have eq := (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode page))).eqTrans
    (Opening.Birth.pageFuel _ _)
  have pass := admissible q lt fr src (Annotation.head counter₀) (Annotation.head data)
    (Annotation.tail env) (Annotation.head rest) (Annotation.tail rest) (liveEq eq.symmEq live)
  have cred := (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode
    (Annotation.head pivot)))).eqTrans (Opening.Birth.creditEq _ _ _)
  have cost := replaceBound cred.symmEq (mapOne .succ (mapOne gradeCode src.symmEq)) price
  refine Provenance.append (x := Links.target t r) ?_ prev
  rw [readTest]
  refine .conjIntro (absent q.large r tag) ?_
  exact (Transfer.Dest.checkEq _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
    ((selectZero _ _ (Annotation.head left)).eqTrans ((selectLive _ _
      (liveEq tag.symmEq (nodeLive _ _))).eqTrans
      (oldDirect Mode.baseline ((fundingTest _ (Links.number r) (sourceF r) (Annotation.origin t) (Annotation.pivot t)
        (counter t) (Annotation.left t) (Annotation.frame t) (Annotation.page t)
        (Links.context r) (Annotation.deps t) (Links.notes r) (children r)).intro
        cost (grant _ _ _ _ _ pass)))))


end InitialProof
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
