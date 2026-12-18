import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyIssue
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


def binding (point : Proof Δ (Travel.slot (dots (snapshot k p b)) j (Support.point N j key .zero)))
    (hit : Proof Δ (Travel.slot labels key (Support.Check.Origin.label F xs)))
    (edge : Proof Δ (boundedEdge (snapshot k p b) i j))
    (early : Proof Δ (Env.live j xs))
    (obj : Proof Δ (.eq (Env.obj w) (TreeScan.push j xs)))
    (nums : Proof Δ (.eq (Env.nums w) .zero)) :
    Proof Δ (Seal.Match.atPage labels N (Prefix.Check.body k b) i j (Env.extended false w i) (insMatrix F)) := by
  have eq := pairFields.right (Γ := Δ) (archive k p) (Prefix.Check.body k b)
  have ds := mapOne .leftCode eq
  have down₀ := mapOne .rightCode (mapOne .leftCode (mapOne .rightCode eq))
  have frame := Env.extendEq (Δ := Δ) false w i
  exact Seal.Match.write ((mapTwo Lists.lookup ds.symmEq (.refl _)).eqTrans point) hit
    (replaceBound (mapOne Lists.size ds) (.refl _) (.conjLeft edge))
    (changeMem down₀.symmEq (.conjRight (.conjRight edge))) early (.refl _)
    ((Proof.conjLeft frame).eqTrans (mapTwo .nodeCode (.refl _) obj))
    ((Proof.conjRight frame).eqTrans nums)

def positive (tree : Proof Δ (Parametric.valid ρ N p s log w (rightHole F) x c))
    (guard : Proof Δ (Seal.Tree.ok labels tape bound s c)) :
    Proof Δ (Seal.Tree.ok labels tape bound s (lhs (rhs (lhs c)))) := by
  have obj := Proof.conjRight (Proof.conjRight (Parametric.object tree))
  have h := Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjRight (read tree guard)))) (headEq _ _)
  have kids := Proof.impElim (Proof.conjLeft (Proof.conjRight (read obj h))) (headEq _ _)
  have rest := Proof.conjRight (Proof.conjRight (Parametric.split obj))
  have branch := Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) rest
  exact .conjLeft (.impElim (.conjLeft (.conjRight (read branch (.conjRight kids)))) (headEq _ _))

def rightData (k : Nat) (labels tape N p b table log key F xs w x c : Term n) :=
  let j := Facts.pt w .zero
  Formula.conj (.eq (size labels) (size p)) (.conj (.eq (size tape) (size p))
    (.conj (Inputs.inRange p .zero) (.conj (Identity.state k p b)
      (.conj (valid k labels tape N p table log) (.conj (Seal.Match.valid labels tape N)
        (.conj (Travel.slot (dots (snapshot k p b)) j (Support.point N j key .zero))
          (.conj (Travel.slot labels key (Support.Check.Origin.label F xs))
            (.conj (Env.live j xs) (.conj (.eq (Env.obj w) (TreeScan.push j xs))
              (.conj (.eq (Env.nums w) .zero)
                (.conj (certified k N table p b log labels w (rightHole F) x c)
                  (Seal.Tree.ok labels tape (size tape) (snapshot k p b) c))))))))))))

def rightResult (k : Nat) (labels tape N p b table log l F w x c : Term n) :=
  Formula.conj (rightAnswer k N table p b log labels w F x c)
    (issued k labels tape N p b table log l (lhs x) (Facts.pt w .zero)
      (Env.extended false w (lhs x)) (insMatrix F) (lhs (rhs (rhs x))) (lhs (rhs (lhs c))))

def issueRight (l : Term n)
    (h : Proof Δ (rightData k labels tape N p b table log key F xs w x c)) :
    Proof Δ (rightResult k labels tape N p b table log l F w x c) := by
  have pos := Proof.conjRight (Proof.conjRight h)
  have old := Proof.conjRight (Proof.conjRight pos)
  have atKey := Proof.conjRight (Proof.conjRight old)
  have env := Proof.conjRight (Proof.conjRight atKey)
  have nums := Proof.conjRight (Proof.conjRight env)
  have tree := Proof.conjLeft (Proof.conjRight nums)
  have answer := SetReply.right tree
  have edge := Proof.conjRight answer
  have frozen := binding (Proof.conjLeft atKey) (Proof.conjLeft (Proof.conjRight atKey))
    (Proof.conjLeft edge) (Proof.conjLeft env) (Proof.conjLeft (Proof.conjRight env)) (Proof.conjLeft nums)
  exact .conjIntro answer (issue l (.conjIntro (.conjLeft h) (.conjIntro (.conjLeft (.conjRight h))
    (.conjIntro (.conjLeft pos) (.conjIntro (.conjLeft (.conjRight pos))
      (.conjIntro (.conjLeft old) (.conjIntro (.conjLeft (.conjRight old))
        (.conjIntro frozen (.conjIntro (.conjLeft (.conjRight edge))
          (positive (.conjLeft tree) (.conjRight (.conjRight nums))))))))))))

def rightLaw (k : Nat) (labels tape N p b table log l key F xs w x c : Term n) :=
  Formula.imp (rightData k labels tape N p b table log key F xs w x c)
    (rightResult k labels tape N p b table log l F w x c)

def issueRightInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (rightLaw k (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (issueRight _ (key := .var 5) (xs := .var 3) (.logical (.premise .zero)))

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
