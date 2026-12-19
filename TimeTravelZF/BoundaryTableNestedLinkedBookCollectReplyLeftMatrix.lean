import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftWitness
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

namespace Left
open Support.Check (rep)

variable {bound : Term n}

def compared (k : Nat) (p b tape F xs x y e : Term n) :=
  let s := snapshot k p b
  let u := Env.get p (Seal.Records.tick s e)
  let j := Seal.Match.pivot e
  let v := Seal.Records.savedFrame s tape e
  let q := Travel.fields (physical k b y) (physical k b (fst (rhs e))) (physical k u j) j (.unary .succ y)
  ObjectWalk.Joint.valid (insMatrix F) (insMatrix F) (Paste.state k (archive k p) u b q)
    (Env.obj v) (translated k u (TreeScan.push x (TreeScan.push y xs)))

def compareAt
    (guard : Proof Δ (strong k (snapshot k p b) tape bound x y e))
    (bank : Proof Δ (Bank.recovered k N p table log labels tape bound (snapshot k p b) key F xs e))
    (hit : Proof Δ (Travel.slot (dots (snapshot k p b)) y (Support.point N y key .zero)))
    (fit : Proof Δ (Support.Check.Scope.oneArg y xs F)) :
    Proof Δ (compared k p b tape F xs x y e) := by
  let s := snapshot k p b
  let u := Env.get p (Seal.Records.tick s e)
  let j := Seal.Match.pivot e
  let r := physical k b (fst (rhs e))
  let v := Seal.Records.savedFrame s tape e
  let p₀ := Seal.Records.savedPage s tape e
  have data := Proof.conjRight bank
  have match₀ := Proof.conjLeft data
  have page := archivedPage (Proof.conjLeft (Proof.conjRight data))
  have ds := mapOne .leftCode ((pairFields.right (archive k p) _).eqTrans page)
  have slot : Proof Δ (Travel.slot (dots (snapshot k p u)) j (Support.point N j key .zero)) :=
    (mapTwo Lists.lookup ds (.refl _)).eqTrans (.conjLeft match₀)
  have info := Proof.conjRight match₀
  have len := Birth.pageSize (Δ := Δ) (k := k) (u := u) (past := p₀)
    ((mapOne .leftCode page.symmEq).eqTrans (pairFields.left _ _))
  have pos := replaceBound len (.refl _) (Proof.conjLeft info)
  have edge := lowerEdge page (Proof.conjLeft (Proof.conjRight info))
  have saved := Proof.conjRight (Proof.conjRight info)
  have obj := Proof.conjLeft (Proof.conjRight (Proof.conjRight saved))
  have rows := parameters (archive k p) r (.unary .succ y) (canonical slot) (canonical hit)
    (Proof.conjLeft saved) (Proof.conjLeft fit)
  have wit := fromImage u (physical k b y) (physical k u j) (.unary .succ y) guard pos edge
  have cmp := Seal.Match.project j (Merge.image k u y) rows (Proof.conjRight fit) wit
  have tail := mappedCons (Δ := Δ) (Machine.Trip.shift k) y xs (Merge.count u)
  have shifted := (mappedCons (Δ := Δ) (Machine.Trip.shift k) x (TreeScan.push y xs) (Merge.count u)).eqTrans
    (mapTwo .nodeCode (.refl _) tail)
  exact ObjectWalk.Reverse.flipValid (ObjectWalk.Reverse.resetRight obj
    (ObjectWalk.Reverse.flipValid (ObjectWalk.Reverse.resetRight shifted cmp)))

def compareLaw (k : Nat) (N p b table log labels tape bound x y e key F xs : Term n) :=
  let s := snapshot k p b
  Formula.imp (strong k s tape bound x y e)
    (.imp (Bank.recovered k N p table log labels tape bound s key F xs e)
      (.imp (Travel.slot (dots s) y (Support.point N y key .zero))
        (.imp (Support.Check.Scope.oneArg y xs F) (compared k p b tape F xs x y e))))

def compareInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (compareLaw k (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  iterate 4 apply Proof.impIntro
  exact compareAt (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end Left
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
