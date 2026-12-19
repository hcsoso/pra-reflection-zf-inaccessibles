import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossMinimumPrepare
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
namespace Lower
open Left.Register (clock papers localData clauses)
open Service.Least (two formulas replies certificates)
open Ledger.Minimum.Gate (catalog)
open Path.Retain
open Source.Quote (form)

def castGuard {G : TagReturn.Guard} (ef : Proof Δ (.eq g f)) (ex : Proof Δ (.eq t x))
    (old : Proof Δ (Parametric.valid G.op N p s log y f x (TreeScan.node (Cert.header f x y z) a b))) :
    Proof Δ (Parametric.valid G.op N p s log y g t (TreeScan.node (Cert.header g t y z) a b)) :=
  Parametric.changeCert (mapTwo .nodeCode
    (mapTwo .pairCode ef (mapTwo .pairCode ex (.refl _))) (.refl _))
    (Parametric.relabel (.refl _) ef.symmEq ex.symmEq old)

def leafGuard (G : TagReturn.Guard) (A : Aux.F) (σ : Nat → Aux.Num)
    (old : Proof Δ (Parametric.valid G.op N p s log y (val (form (A.substN σ))) x c))
    (stop : Proof Δ (Cert.terminalTag (val (form A)))) :
    let f := val (form A)
    Proof Δ (Parametric.valid G.op N p s log v f x
      (TreeScan.node (Cert.header f x v (Cert.pointer c)) .zero .zero)) := by
  have eq := Proof.conjLeft (Links.weak (Signature.reverse (Signature.numbers (Δ := Δ) A σ)))
  exact Parametric.make (.conjIntro (G.change eq (Parametric.active old))
    (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft stop)) assumeEq)))
      (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft (Proof.conjRight stop))) assumeEq)))
        (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjRight (Proof.conjRight stop))) assumeEq))))))

def liftGuard (G : TagReturn.Guard) {y v x c : Term n} (A : Aux.F) (σ : Nat → Aux.Num)
    (old : Proof Δ (Parametric.valid G.op N p s log y (val (form (A.substN σ))) x c)) :
    Proof Δ (Parametric.valid G.op N p s log v (val (form A)) x (NumericLift.rebuild A v x c)) := by
  cases A
  case eq => exact leafGuard G _ σ old (NumericLift.terminal 0 (by decide) _)
  case mem => exact leafGuard G _ σ old (NumericLift.terminal 1 (by decide) _)
  case prec => exact leafGuard G _ σ old (NumericLift.terminal 2 (by decide) _)
  case roof => exact leafGuard G _ σ old (NumericLift.terminal 3 (by decide) _)
  case bank => exact leafGuard G _ σ old (NumericLift.terminal 4 (by decide) _)
  case row => exact leafGuard G _ σ old (NumericLift.terminal 5 (by decide) _)
  case numEq => exact leafGuard G _ σ old (NumericLift.terminal 6 (by decide) _)
  case lt => exact leafGuard G _ σ old (NumericLift.terminal 7 (by decide) _)
  case neg => exact leafGuard G _ σ old (NumericLift.terminal 8 (by decide) _)
  case conj A B =>
    have dst := NumericLift.pairEq (Δ := Δ) A B
    have src := NumericLift.pairEq (Δ := Δ) (A.substN σ) (B.substN σ)
    have kids := Parametric.split (Parametric.relabel (.refl _) src (.refl _) old)
    have l := liftGuard G (v := v) A σ (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft (.conjRight kids)))
    have r := liftGuard G (v := v) B σ (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight (.conjRight kids)))
    exact castGuard (G := G) dst (.conjLeft kids) (TagReturn.combine (k := G) (Cert.pointer c) l r)
  case ex A =>
    have dst := Library.Encode.tag 10 (Library.Encode.ident (Δ := Δ) (form A))
    have src := Library.Encode.tag 10 (Library.Encode.ident (Δ := Δ) (form (A.substN σ)))
    have kid := Parametric.object (Parametric.relabel (.refl _) src (.refl _) old)
    have sub := liftGuard G (v := Env.extended false v (lhs x)) A σ (.conjRight (.conjRight kid))
    exact castGuard (G := G) dst (.conjLeft kid) (TagReturn.packObject (k := G) (Cert.pointer c) .zero (.conjLeft (.conjRight kid)) sub)
  case exN A =>
    have dst := Library.Encode.tag 11 (Library.Encode.ident (Δ := Δ) (form A))
    have src := Library.Encode.tag 11 (Library.Encode.ident (Δ := Δ) (form (A.substN (Aux.under σ))))
    have kid := Parametric.number (Parametric.relabel (.refl _) src (.refl _) old)
    have sub := liftGuard G (v := Env.extended true v (lhs x)) A (Aux.under σ) (.conjRight kid)
    exact castGuard (G := G) dst (.conjLeft kid) (TagReturn.packNumber (k := G) (Cert.pointer c) .zero sub)
termination_by structural A


end Lower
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
