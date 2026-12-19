import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterForward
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
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
namespace Quoted
open Theory.Compile.TowerReplay (rules)
open TreeScan.Library
open Aux
open Aux.Replay.Numeric.Source.Quote (form addr)
variable {site : Site} {o m : Nat}

variable {A₀ : Aux.F} {t₀ : Aux.Tree} {term₀ : Aux.Num}
open Read (subject)

def numberWitness (at₀ : At k Δ u ⟨.witnessN A₀ t₀,o,m,Γ⟩) :
    let x := subject u
    let g := Read.context u
    let d := val (form A₀)
    Proof Δ (.conj (.eq x (unaryCell 8 d g (lhs x)))
      (.conj (mem g (tagTerm 11 d))
        (TreeScan.provesAt (rules k.pred) (lhs x)
          (TreeScan.push d (val (Encode.env (Γ.map Aux.F.liftN))))))) := by
  have ok : (Tree.witnessN A₀ t₀).check o m Γ = true := at₀.valid.2
  simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  have ea := Encode.ident (Δ := Δ) (form A₀)
  have tail := Encode.ident (Δ := Δ) (Encode.env (Γ.map Aux.F.liftN))
  have shape := at₀.eq.eqTrans (Encode.one 8 ea at₀.same
    (Encode.ident (addr t₀ (A₀ :: Γ.map Aux.F.liftN))))
  have left := (mapOne .leftCode (mapOne .rightCode (mapOne .pred shape))).eqTrans
    (cellLeft _ _ _ _ _)
  exact .conjIntro (shape.eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode left.symmEq (.refl _))))
    (.conjIntro (Links.memberBridge (Encode.presentAt at₀.same ok.1 (Encode.tag 11 ea)))
      (TreeScan.transport left (Encode.cons ea tail).symmEq (at₀.child (.num .here))))

def numberInstance (at₀ : At k Δ u ⟨.instanceN A₀ term₀ t₀,o,m,Γ⟩) :
    let x := subject u
    let g := Read.context u
    let d := val (form A₀)
    let y := val (form (A₀.instN term₀))
    Proof Δ (.conj (.eq x (unaryCell 9 (pair d (val (num term₀))) g (clashCell y (deniedCtx y g))))
      (.conj (mem g (Exit.neg (tagTerm 11 d)))
        (.conj (mem g (Exit.premise (lhs x))) (.eq (Exit.premise (lhs x)) y)))) := by
  obtain ⟨⟨pos,rfl⟩,checked⟩ := at₀.valid
  simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at checked
  have ea := Encode.ident (Δ := Δ) (form A₀)
  have eb := Encode.ident (Δ := Δ) (form (A₀.instN term₀))
  have key := Encode.join ea (Encode.ident (num term₀))
  have child := Encode.tip eb (Encode.cons (Encode.tag 8 eb) at₀.same)
  have shape := at₀.eq.eqTrans (Encode.one 9 key at₀.same child)
  have left := (mapOne .leftCode (mapOne .rightCode (mapOne .pred shape))).eqTrans
    (cellLeft _ _ _ _ _)
  have prem := Inst.suppliedEq ((ctxMap left).eqTrans (cellContext _ _ _ _ _))
  exact .conjIntro shape (.conjIntro
    (Links.memberBridge (Encode.presentAt at₀.same checked.1.2 (Encode.tag 8 (Encode.tag 11 ea))))
    (.conjIntro (Links.memberBridge (Encode.presentAt at₀.same pos prem.symmEq)) prem))

def queued {d₀ : Nat} (numCase : d₀ = 8 ∨ d₀ = 9)
    (old : Proof Δ (Replay.active k init rest decide scanner a i table pc x log labels w shelf ctx xs cs))
    (shape : Proof Δ (.eq x (unaryCell d₀ b ctx l))) :
    Proof Δ (.eq (Block.queued k init rest decide (SourceBudget.input k a) i)
      (Decode.branch pc x w ctx xs cs log shelf)) :=
  Forward.queued (by omega) (by omega) (by omega) (.conjLeft (Replay.recover old)) shape

end Quoted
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
