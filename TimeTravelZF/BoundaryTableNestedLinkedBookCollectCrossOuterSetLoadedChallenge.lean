import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedFuel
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

open TreeScan.ClosedUse (form)
open ProofTree.Context (resume branchEnv)
open Ledger.Facts (pt)
variable {args certs vals origin : Term n} {fallback : Program 3}

def openBody (d₀ : Request) :
    Proof Δ (.eq (form d₀.body)
      (tagTerm 10 (joinCode 9 (joinCode 2 .zero .one) (Exit.neg (form (matrix d₀)))))) :=
  (spelling d₀).eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode (GraphLeaf.Step.encoded 0 1) (.refl _))))

def challenge (d₀ : Request) (k : Nat) (N table p b log labels t x c : Term n) :=
  Formula.conj (Travel.Agreement.agrees (snapshot k p b) (lhs x) (lhs x))
    (.conj (boundedEdge (snapshot k p b) (lhs x) (index t))
      (SetReply.certified k N table p b log labels (Env.extended false (ProofTree.Context.resume t) (lhs x))
        (Exit.neg (form (matrix d₀))) (rhs (rhs x)) (rhs (lhs c))))

def extract (d₀ : Request)
    (row : Proof Δ (boundary k t r))
    (kind : Proof Δ (identifies d₀ (sourceF r) (Annotation.frame t)))
    (root₀ : Proof Δ (SetReply.certified k N table p b log labels (ProofTree.Context.resume t) (sourceF r) x c)) :
    Proof Δ (challenge d₀ k N table p b log labels t x c) := by
  have obj := SetReply.witness (SetReply.relabel ((Proof.conjRight kind).eqTrans (openBody d₀)) root₀)
  have kids := SetReply.split (Proof.conjRight obj)
  have edge := SetReply.edge (Proof.conjLeft kids)
  have target := liveSlot (branchEnv (counter t) (Annotation.frame t)) row
  exact .conjIntro (.conjLeft obj)
    (.conjIntro (Answer.retarget (.conjRight target) edge) (.conjRight kids))

def valueAt (k : Nat) (N args certs f : Term n) :=
  ProofTree.Move.proofAt (Shelf.liveTree k N args certs f)

def recover (d₀ : Request)
    (h : Proof Δ (pending k init rest fallback scanner a i table log labels w shelf args certs f origin))
    (rows : let g := SourceBudget.input k a
            let src := Batch.Mixed.now k (Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)) g i
            Proof Δ (Shelf.valid k (header g).budget table src.log src.board log (size log) w args vals certs))
    (history : Proof Δ (ArithmeticReturn.checks log shelf args vals certs))
    (deny : Proof Δ (mem args (Exit.neg f))) (pos : Proof Δ (mem args f))
    (row : Proof Δ (boundary k (note (selectedKey args certs f)) (refAt (fst (selectedKey args certs f)))))
    (kind : Proof Δ (identifies d₀ (sourceF (refAt (fst (selectedKey args certs f))))
      (Annotation.frame (note (selectedKey args certs f))))) :
    let g := SourceBudget.input k a
    let N := (header g).budget
    let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
    let dst := Batch.Mixed.now k pol g (.unary .succ i)
    Proof Δ (.conj (nonzeroTerm (Frame.fuel dst.board))
      (challenge d₀ k N table dst.log dst.board log labels (note (selectedKey args certs f))
        (valueAt k N args certs f) (Shelf.returnedTree k N args certs f))) := by
  have land := Proof.conjLeft h
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight land))
  have match₀ := Proof.conjLeft (Proof.conjRight data)
  have reply := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight h)))
  have restored := ArithmeticReturn.deliver rows history deny pos (.conjLeft land) match₀
  exact .conjIntro (atReturn h rows deny row)
    (extract d₀ row kind (SetReply.receive reply restored))

def copiedEdge (u : Term n) {d₀ : Request} (row : Proof Δ (boundary k t r))
    (h : Proof Δ (challenge d₀ k N table p b log labels t x c)) :
    Proof Δ (mem (down b) (pair (lhs x) (Env.get (Merge.translated k u (Env.obj (Annotation.frame t))) .zero))) := by
  have edge := Answer.retarget (copied u row).symmEq (.conjLeft (.conjRight h))
  exact changeMem (mapOne .rightCode (Prefix.Check.graphEq (Supply.archive k p) k b).symmEq)
    (.conjRight (.conjRight edge))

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
