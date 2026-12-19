import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyMobileIssue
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

namespace Replay
namespace SetReply
open Reindex
open Shelf (liveTree returnedTree)
open Support.Check.Origin (insMatrix colMatrix colHole)
open Support.Check.Scope (bodyOf argsOf)
variable {args vals certs origin : Term n} {fallback other alternate : Program 3}

namespace Ticket
variable {tape : Term n} {ρ : Program 2}
open Support.Check.Origin (label)

namespace MobilePair
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace Bank
def recovered (k : Nat) (N p table log labels tape bound s key F xs e : Term n) :=
  let j := Seal.Records.tick s e
  let u := Seal.Records.savedPage s tape e
  let w := Seal.Records.savedFrame s tape e
  let c := snd (Seal.Records.savedArg e)
  Formula.conj (Internal.lower bound (.unary .succ j))
    (.conj (Seal.Match.boundTo N u (Seal.Match.member e) (Seal.Match.pivot e) key F xs w (Seal.Records.savedFormula s tape e))
      (atTick k labels tape N p table log j u w (insMatrix F) (fst (Seal.Records.savedArg e)) c))

set_option maxHeartbeats 800000 in
def recover (old : Proof Δ (valid k labels tape N p table log))
    (aligned : Proof Δ (Seal.Match.valid labels tape N))
    (pages : Proof Δ (.eq (fst s) (archive k p)))
    (board : Proof Δ (Color.Checked.state s))
    (guard : Proof Δ (Seal.check s tape bound i j e))
    (point : Proof Δ (Travel.slot (dots s) j (Support.point N j key .zero)))
    (hit : Proof Δ (Travel.slot labels key (Support.Check.Origin.label F xs))) :
    Proof Δ (recovered k N p table log labels tape bound s key F xs e) := by
  have info := lookup old guard
  have h := Proof.conjRight info
  have page := (mapTwo Lists.lookup pages (.refl _)).eqTrans (Proof.conjLeft h)
  have id := Seal.Match.identify board guard page (Seal.Match.fetch aligned guard) point hit
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight id))))
  exact .conjIntro (.conjLeft info) (.conjIntro id
    (.conjIntro (.conjLeft h) (.conjIntro (SetReply.relabel eq (.conjLeft (.conjRight h)))
      (.conjRight (.conjRight h)))))

def insertion (tree : Proof Δ (Parametric.valid ρ N p s log w (joinCode 1 .zero .one) x c))
    (guard : Proof Δ (MobilePair.Tree.ok k labels tape bound s c))
    (tag : Proof Δ (Ledger.tagged labels s (Facts.pt w .one) (Support.Check.Origin.label F xs))) :
    Proof Δ (MobilePair.strong k s tape bound (Facts.pt w .zero) (Facts.pt w .one) x) := by
  have h := Proof.impElim (Proof.conjLeft (MobilePair.Tree.read tree guard)) (headEq _ _)
  have l := mapTwo getDefault (Proof.refl (Δ := Δ) (Env.obj w)) (ProofTree.leftField 1 .zero .one)
  have r := mapTwo getDefault (Proof.refl (Δ := Δ) (Env.obj w)) (ProofTree.rightField 1 .zero .one)
  have atPos := Ledger.moveTag (Ledger.reflex s r.symmEq) tag
  exact MobilePair.change l r (.refl _) (.impElim (.impElim h (.conjLeft atPos))
    ((Ledger.headEqOf (Inputs.value (.conjRight atPos))).eqTrans (headEq _ _)))

def fromLeft (tree : Proof Δ (Parametric.valid ρ N p s log w (leftHole F) x c))
    (guard : Proof Δ (MobilePair.Tree.ok k labels tape bound s c))
    (tag : Proof Δ (Ledger.tagged labels s (Facts.pt w .zero) (Support.Check.Origin.label F xs))) :
    Proof Δ (.conj (MobilePair.strong k s tape bound (lhs x) (Facts.pt w .zero) (lhs (rhs x)))
      (MobilePair.Tree.ok k labels tape bound s (rhs (lhs c)))) := by
  have obj := Proof.conjRight (Proof.conjRight (Parametric.object tree))
  have h := Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjRight (MobilePair.Tree.read tree guard)))) (headEq _ _)
  have leaf := Proof.conjLeft (Proof.conjRight (Parametric.split obj))
  have kids := Proof.impElim (Proof.conjLeft (Proof.conjRight (MobilePair.Tree.read obj h))) (headEq _ _)
  have eq := shiftPoint (Δ := Δ) w (lhs x) .zero
  have marked := Ledger.moveTag (Ledger.reflex s eq.symmEq) tag
  exact .conjIntro (MobilePair.change (firstPoint _ _) eq (.refl _)
    (insertion (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) leaf)
      (.conjLeft kids) marked)) (.conjRight kids)

def conditions (k : Nat) (N p table b log labels tape bound key F xs w x c : Term n) :=
  let s := snapshot k p b
  let j := Facts.pt w .zero
  Formula.conj (valid k labels tape N p table log)
    (.conj (Seal.Match.valid labels tape N)
      (.conj (Color.Checked.state s)
        (.conj (Travel.slot (dots s) j (Support.point N j key .zero))
          (.conj (Travel.slot labels key (Support.Check.Origin.label F xs))
            (.conj (certified k N table p b log labels w (leftHole F) x c)
              (MobilePair.Tree.ok k labels tape bound s c))))))

def result (k : Nat) (N p table b log labels tape bound key F xs w x c : Term n) :=
  let s := snapshot k p b
  let e := lhs (rhs x)
  Formula.conj (leftAnswer k N table p b log labels w F x c)
    (.conj (.conj (MobilePair.strong k s tape bound (lhs x) (Facts.pt w .zero) e)
      (MobilePair.Tree.ok k labels tape bound s (rhs (lhs c))))
      (recovered k N p table log labels tape bound s key F xs e))

def reopen (h : Proof Δ (conditions k N p table b log labels tape bound key F xs w x c)) :
    Proof Δ (result k N p table b log labels tape bound key F xs w x c) := by
  have board := Proof.conjRight (Proof.conjRight h)
  have point := Proof.conjLeft (Proof.conjRight board)
  have more := Proof.conjRight (Proof.conjRight board)
  have hit := Proof.conjLeft more
  have now := Inputs.value point
  have stamp := (mapOne .leftCode (mapOne .rightCode now)).eqTrans (Seal.Match.stampAt _ _ _)
  have incoming := Proof.conjLeft (Proof.conjRight more)
  have guard := fromLeft (Proof.conjLeft incoming) (Proof.conjRight (Proof.conjRight more))
    (xs := xs) (.conjIntro ((mapOne .leftCode now).eqTrans (pairFields.left _ _))
      ((mapTwo Lists.lookup (.refl _) stamp).eqTrans hit))
  refine .conjIntro (SetReply.left incoming) (.conjIntro guard ?_)
  exact recover (.conjLeft h) (.conjLeft (.conjRight h)) (pairFields.left _ _) (.conjLeft board) (.conjLeft (.conjLeft guard)) point hit

def reopenLaw (k : Nat) (N p table b log labels tape bound key F xs w x c : Term n) :=
  Formula.imp (conditions k N p table b log labels tape bound key F xs w x c)
    (result k N p table b log labels tape bound key F xs w x c)

def reopenInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (reopenLaw k (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (reopen (.logical (.premise .zero)))

end Bank
end MobilePair
end Ticket
end SetReply
end Replay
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
