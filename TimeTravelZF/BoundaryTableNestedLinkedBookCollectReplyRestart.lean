import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyCharge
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



def literalCode : Term n := joinCode 1 .zero .one
def newLabels (labels : Term n) := snoc (snoc labels .zero) .zero

def settled (k : Nat) (N p b table log labels tape w u m y d : Term n) :=
  let v := Env.extended false w u
  let f : Term n := literalCode
  let ctx := Service.Least.two f (Exit.neg f)
  let vals := Service.Least.two m y
  let trees := Service.Least.two (Depth.atom v f m) d
  Formula.conj (.eq (size labels) (size p))
    (.conj (.eq (size tape) (size p))
      (.conj (valid k labels tape N p table log)
        (.conj (Seal.Match.valid labels tape N)
          (.conj (Synthesis.ready k N table p b log (size log) v ctx vals trees labels)
            (Seal.Tree.aligned labels tape (size tape) (snapshot k p b) ctx vals trees)))))

def completeRows (pages : Proof Δ (.eq P p)) (board : Proof Δ (.eq B b))
    (len : Proof Δ (.eq (size labels) (size p))) (sync : Proof Δ (.eq (size tape) (size p)))
    (bank : Proof Δ (valid k labels tape N p table log))
    (matches₀ : Proof Δ (Seal.Match.valid labels tape N))
    (yes : Proof Δ (atomChecked k N p b table log labels tape w u m))
    (no : Proof Δ (.conj (certified k N table p b log labels (Env.extended false w u)
      (Exit.neg literalCode) y d) (Seal.Tree.ok labels tape (size tape) (snapshot k p b) d))) :
    Proof Δ (settled k N P B table log labels tape w u m y d) := by
  have eq := mapOne Lists.size pages.symmEq
  have pos := relocate pages board yes
  have neg := relocate pages board no
  exact .conjIntro (len.eqTrans eq) (.conjIntro (sync.eqTrans eq)
    (.conjIntro (rebase pages bank) (.conjIntro matches₀
      (.conjIntro (Service.Least.clashRows (.conjLeft pos) (.conjLeft neg))
        (Seal.Tree.add (Seal.Tree.add (Seal.Tree.empty _ _ _ _) (.conjRight neg)) (.conjRight pos))))))

def resumed (k : Nat) (labels tape N p b table log F w x c P B : Term n) :=
  let more := pairTape k N p (debit b) tape w x c F
  let m := pairProof k N p (debit b) (lhs x) (Facts.pt w .zero) (pair (lhs (rhs (rhs x))) (lhs (rhs (lhs c))))
  settled k N P B table log (newLabels labels) more w (lhs x) m (rhs (rhs (rhs x))) (rhs (rhs (lhs c)))

set_option maxHeartbeats 1400000 in
def resumeAt (pages : Proof Δ (.eq P (Series.logAt k N p (debit b) .zero 2)))
    (board : Proof Δ (.eq B (Series.body k N p (debit b) .zero 2)))
    (h : Proof Δ (rightData k labels tape N p b table log key F xs w x c)) :
    Proof Δ (resumed k labels tape N p b table log F w x c P B) := by
  have reply := oppose (pay h)
  have out := Proof.conjLeft (Proof.conjLeft reply)
  have data := Proof.conjRight (Proof.conjRight out)
  have old := Proof.conjRight (Proof.conjRight data)
  have env := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight old)))
  have full := Proof.conjRight (Proof.conjRight (Proof.conjRight env))
  have guard := negative (Proof.conjLeft (Proof.conjLeft full)) (Proof.conjRight full)
  exact completeRows pages board (.conjLeft out) (.conjLeft (.conjRight out))
    (.conjLeft old) (.conjLeft (.conjRight old)) (.conjLeft (.conjRight reply))
    (.conjIntro (.conjRight (.conjRight reply)) guard)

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
