import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyRenewPrepare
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

def literal (h : Proof Δ (MobilePair.strong k s tape bound u (Facts.pt w .zero) m)) :
    Proof Δ (MobilePair.Tree.ok k labels tape bound s
      (Depth.atom (Env.extended false w u) literalCode m)) := by
  let v := Env.extended false w u
  have same := Proof.refl (Δ := Δ) (Env.obj v)
  have l := (firstPoint (Δ := Δ) w u).symmEq.eqTrans
    (mapTwo getDefault same (ProofTree.leftField 1 .zero .one).symmEq)
  have r := (shiftPoint (Δ := Δ) w u .zero).symmEq.eqTrans
    (mapTwo getDefault same (ProofTree.rightField 1 .zero .one).symmEq)
  have ok := MobilePair.change l r (Proof.refl m) h
  exact MobilePair.Tree.make _ _ (.conjIntro
    (.impIntro (.impIntro (.impIntro (PRA.under _ (PRA.under _ (PRA.under _ ok))))))
    (.conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide)) (inactive (by decide)))))

def picked (neg : Term n) (h : Proof Δ (MobilePair.strong k s tape bound u (Facts.pt w .zero) m)) :
    let v := Env.extended false w u
    let f : Term n := literalCode
    let args := Service.Least.two f (Exit.neg f)
    let certs := Service.Least.two (Depth.atom v f m) neg
    Proof Δ (MobilePair.Tree.ok k labels tape bound s (Inputs.pick args certs f)) := by
  have eq := Saved.Dependencies.Scope.pickFirst (Δ := Δ) (literalCode : Term n)
    (TreeScan.push (Exit.neg literalCode) .zero) (Depth.atom (Env.extended false w u) literalCode m)
    (TreeScan.push neg .zero)
  exact (mapTwo (paramCourse (MobilePair.Tree.step k)) eq (.refl _)).eqTrans (literal h)

def renewed (k : Nat) (N p b table log labels tape w x c F P B : Term n) :=
  let more := pairTape k N p (debit b) tape w x c F
  let next := newLabels labels
  let m := pairProof k N p (debit b) (lhs x) (Facts.pt w .zero) (pair (lhs (rhs (rhs x))) (lhs (rhs (lhs c))))
  let v := Env.extended false w (lhs x)
  let f : Term n := literalCode
  let args := Service.Least.two f (Exit.neg f)
  let certs := Service.Least.two (Depth.atom v f m) (rhs (rhs (lhs c)))
  Formula.conj (.eq (size more) (size P))
    (.conj (valid k next more N P table log)
      (.conj (Seal.Match.valid next more N)
        (MobilePair.Tree.ok k next more (size more) (snapshot k P B) (Inputs.pick args certs f))))

def renew (pages : Proof Δ (.eq P (Series.logAt k N p (debit b) .zero 2)))
    (board : Proof Δ (.eq B (Series.body k N p (debit b) .zero 2)))
    (h : Proof Δ (rightData k labels tape N p b table log key F xs w x c)) :
    Proof Δ (renewed k N p b table log labels tape w x c F P B) := by
  have result := runPair (pay h)
  have out := Proof.conjLeft result
  have old := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight out)))
  have guard := Proof.conjRight (Proof.conjRight result)
  have eq := Paste.viewEq k pages board
  exact .conjIntro ((Proof.conjLeft (Proof.conjRight out)).eqTrans (mapOne Lists.size pages.symmEq))
    (.conjIntro (rebase pages (.conjLeft old)) (.conjIntro (.conjLeft (.conjRight old))
      ((mapTwo (paramCourse (MobilePair.Tree.step k)) (.refl _)
        (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) eq))).eqTrans
          (picked (rhs (rhs (lhs c))) guard))))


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
