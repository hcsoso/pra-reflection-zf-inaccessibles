import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossMatrix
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

def parameterAt (p : Term n) (old : Proof Δ (saved k N b w))
    (lt : Proof Δ (Internal.lower (prior w) (.unary .succ f))) :
    Proof Δ (Travel.Agreement.agrees (finalState k N p b w) f (image k (debit b) f)) := by
  have hit := Proof.conjLeft (Proof.conjRight (pay (.conjRight (.conjRight old))))
  have hx := extendBound (withinPrev (Paste.boundOf hit)) lt
  exact OrdinaryCall.joinedAgreement (archive k (savedPage p (debit b))) hx
    (Merge.stillPresent N p hx) (agreeParameter p old lt)

def parameters (p : Term n) (old : Proof Δ (saved k N b w))
    (early : Proof Δ (Env.live (prior w) xs)) :
    Proof Δ (Rows.done (finalState k N p b w) xs xs (translated k (debit b) xs)) := by
  refine Inputs.build (.refl _) (View.mappedSize _ _ _) (.impIntro ?_)
  exact Inputs.change (.refl _) (.refl _)
    (Inputs.value (Merge.savedSlot k (debit b) (Inputs.available assumeEq))).symmEq
    (Rows.encode (parameterAt p (PRA.under _ old) (Env.everyIndex (PRA.under _ early) _)))

def rightSelf (N p w : Term n) (hx : Proof Δ (inBoard k b x)) :
    let j := image k (debit b) x
    Proof Δ (Travel.Agreement.agrees (finalState k N p b w) j j) := by
  let u := debit b
  let q := travelData k N p b w
  let ar := archive k (savedPage p u)
  let B := Return.now k N p u
  exact Paste.diagonal k ar u B q
    (replaceBound (Paste.sizeEq k ar u B q).symmEq (.refl _)
      (Merge.rightBound u q (Merge.stillPresent N p (Batch.chargedLive hx))))

def denialEnv (k : Nat) (b t u : Term n) :=
  Nested.Right.moved k (debit b) (Env.extended false (ProofTree.Context.resume t) u)

def recipient (k : Nat) (b w u : Term n) :=
  receiverAt u (image k (debit b) (rep w)) (argsOf w)

def denialMatch (k : Nat) (N p b t u : Term n) :=
  let w := Annotation.frame t
  let g := Exit.neg (target (matrix w))
  Path.Retain.PhysicalReturn.matchAt (finalState k N p b w)
    (denialEnv k b t u) (recipient k b w u) g g

def alignDenial
    (old : Proof Δ (saved k N b (Annotation.frame t)))
    (safe : Proof Δ (Safe.collection N (snapshot k p b) t r))
    (closed : Proof Δ (Ledger.Floyd.boardClosed (snapshot k p b)))
    (edge : Proof Δ (boundedEdge (snapshot k p b) u (Support.Check.chosen (Annotation.frame t)))) :
    Proof Δ (denialMatch k N p b t u) := by
  let w := Annotation.frame t
  let ps := argsOf w
  let U := debit b
  let j := image k U (rep w)
  let ar := archive k (savedPage p U)
  have scope := Proof.conjLeft (Proof.conjRight safe)
  have rows := parameters p old (Proof.conjLeft scope)
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight old))))
  have roof := rightSelf N p w (Paste.boundOf hit)
  have hx := Batch.chargedLive (Proof.conjLeft (unpackEdge edge))
  have arg := OrdinaryCall.joinedAgreement ar hx (Merge.stillPresent N p hx) (agreeInput old closed edge)
  have all := Rows.prepend u (Rows.prepend j rows roof) arg
  have cmp := Seal.Back.compareTarget (Proof.conjRight (Proof.conjRight scope)) all
  have init := ProofTree.Context.branchEnv (Δ := Δ) (Annotation.counter t) w
  have out := Env.unpack (Proof.refl (Δ := Δ) (receiverAt u j ps))
  have first := Env.extendEq (Δ := Δ) false (ProofTree.Context.resume t) u
  have move := Nested.Right.projections (Δ := Δ) k U (Env.extended false (ProofTree.Context.resume t) u)
  have prev := (Proof.conjLeft first).eqTrans (mapTwo .nodeCode (.refl _) (objects t (Proof.conjLeft old)))
  have tail := mappedCons (Δ := Δ) (Machine.Trip.shift k) (rep w) ps (Merge.count U)
  have shifted := (mappedCons (Δ := Δ) (Machine.Trip.shift k) u (TreeScan.push (rep w) ps) (Merge.count U)).eqTrans
    (mapTwo .nodeCode (.refl _) tail)
  have obj := (Proof.conjLeft move).eqTrans ((mapTwo (Machine.Trip.slots k) prev (.refl _)).eqTrans shifted)
  have link := ObjectWalk.Reverse.flipValid (ObjectWalk.Reverse.resetRight obj cmp)
  have walk := ObjectWalk.Reverse.resetRight (Proof.conjLeft out) link
  have info := Proof.conjRight (Proof.conjRight (Proof.conjRight safe))
  have shape := Support.Check.Scope.extract (Proof.conjRight (Proof.conjRight (Proof.conjRight info)))
  have nil := (Proof.conjRight init).eqTrans (Proof.conjLeft (Proof.conjRight (Proof.conjRight shape)))
  have same := (Proof.conjRight move).eqTrans ((Proof.conjRight first).eqTrans
    (nil.eqTrans (Proof.conjRight out).symmEq))
  exact .conjIntro (.conjLeft (Paste.physical k ar U (Return.now k N p U) (travelData k N p b w)))
    (.conjIntro (Links.formulaEq (.refl _)) (.conjIntro (Cert.Vault.Frozen.codeEq same (.refl _))
      (ObjectWalk.Reverse.negate walk)))

def denialLaw (k : Nat) (N p b t r u : Term n) :=
  Formula.imp (saved k N b (Annotation.frame t))
    (.imp (Safe.collection N (snapshot k p b) t r)
    (.imp (Ledger.Floyd.boardClosed (snapshot k p b))
    (.imp (boundedEdge (snapshot k p b) u (Support.Check.chosen (Annotation.frame t)))
      (denialMatch k N p b t u))))

def denialInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (denialLaw k (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact alignDenial (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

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
