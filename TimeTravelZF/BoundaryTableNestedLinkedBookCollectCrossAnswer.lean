import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossDrive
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
namespace Answer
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

def modeFive (routes : Proof Δ (Safe.routes N s labels t r))
    (test : Proof Δ (.eq (Service.mode t) (.numeral 5))) :
    Proof Δ (Safe.collection N s t r) := by
  refine Service.dispatch routes ?_ ?_ ?_ ?_ (fun _ => .logical (.premise .zero))
  · intro h
    exact .absurd (.impElim (Anchor.distinct 5 1 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
  · intro h
    exact .absurd (.impElim (Anchor.distinct 5 2 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
  · intro h
    exact .absurd (.impElim (Anchor.distinct 5 3 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
  · intro h
    exact .absurd (.impElim (Anchor.distinct 5 4 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))

def opened (k : Nat) (policy : Program 3) (a i table log labels args certs f : Term n) :=
  let g := SourceBudget.input k a
  let N := (header g).budget
  let dst := Batch.Mixed.now k policy g (.unary .succ i)
  let z := selectedKey args certs f
  let F := bodyOf (selectedFrame z)
  let w := ProofTree.Context.resume (note z)
  let x := ProofTree.Move.proofAt (liveTree k N args certs f)
  let c := returnedTree k N args certs f
  Formula.conj (Safe.collection N (snapshot k dst.log dst.board) (note z) (refAt (fst z)))
    (collectionAnswer k N table dst.log dst.board log labels w (fst F) (snd F) x c)

def recover
    (call : Proof Δ (Call.activeCall k init other rest alternate fallback scanner
      a i table log labels w shelf args vals certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (test : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 5))) :
    Proof Δ (opened k (Left.policyAt k init other rest alternate fallback) a i table log labels args certs f) := by
  have data := Proof.conjRight (Proof.conjRight call)
  have pending := Proof.conjLeft (Proof.impElim (Proof.conjLeft (Proof.conjRight data)) zero)
  have routes := Proof.conjRight (Proof.conjRight pending)
  have safe := modeFive (Proof.conjLeft routes) test
  have reply := Proof.conjRight routes
  have tree := SetReply.receive (Proof.conjLeft reply) (Proof.conjLeft data)
  have fact := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight safe)))
  exact .conjIntro safe (SetReply.collect (SetReply.relabel fact tree))

def objects (t : Term n) (pos : Proof Δ (.eq (rep (Annotation.frame t))
    (.unary .succ (prior (Annotation.frame t))))) :
    let w := Annotation.frame t
    Proof Δ (.eq (Env.obj (ProofTree.Context.resume t)) (TreeScan.push (rep w) (argsOf w))) := by
  let w := Annotation.frame t
  have nz : Proof Δ (Formula.eq (Env.obj w) .zero).neg := by
    apply Proof.impIntro
    have h : Proof (Formula.eq (Env.obj w) .zero :: Δ) (.eq (Env.obj w) .zero) := assumeEq
    have e := (mapOne .leftCode ((mapOne .pred h).eqTrans predZero)).eqTrans Internal.leftZero
    exact .impElim (.succNotZero _) ((PRA.under _ pos.symmEq).eqTrans e)
  exact (Proof.conjLeft (ProofTree.Context.branchEnv _ _)).eqTrans (PairRange.nonempty nz).symmEq

def logicalInput (t : Term n) (pos : Proof Δ (.eq (rep (Annotation.frame t))
    (.unary .succ (prior (Annotation.frame t))))) :
    let w := Annotation.frame t
    Proof Δ (.eq (pt (ProofTree.Context.resume t) (Travel.plus (fst (bodyOf w)) .one))
      (Support.Check.chosen w)) := by
  let j := fst (bodyOf (Annotation.frame t))
  have eq := (addSucc (Δ := Δ) j .zero).eqTrans (mapOne .succ (addZero _))
  exact (mapTwo getDefault (objects t pos) eq).eqTrans (Env.next _ _ _)

def retarget (eq : Proof Δ (.eq y d)) (old : Proof Δ (boundedEdge s x y)) :
    Proof Δ (boundedEdge s x d) :=
  .conjIntro (.conjLeft old) (.conjIntro
    (replaceBound (.refl _) (mapOne .succ eq) (.conjLeft (.conjRight old)))
    ((mapTwo Lists.member (.refl _) (mapTwo .pairCode (.refl _) eq.symmEq)).eqTrans
      (.conjRight (.conjRight old))))

end Answer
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
