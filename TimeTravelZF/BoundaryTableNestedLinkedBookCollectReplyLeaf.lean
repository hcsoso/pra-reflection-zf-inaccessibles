import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplySeal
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

def atomChecked (k : Nat) (N p b table log labels tape w u m : Term n) :=
  let v := Env.extended false w u
  let f := joinCode 1 .zero .one
  let c := Depth.atom v f m
  Formula.conj (certified k N table p b log labels v f m c)
    (Seal.Tree.ok labels tape (size tape) (snapshot k p b) c)

def emitLeaf (N table log : Term n)
    (point : Proof Δ (Travel.slot (dots (snapshot k p b)) (Facts.pt w .zero)
      (Support.point N (Facts.pt w .zero) key .zero)))
    (hit : Proof Δ (Travel.slot labels key (Support.Check.Origin.label F xs)))
    (edge : Proof Δ (boundedEdge (snapshot k p b) u (Facts.pt w .zero)))
    (checked : Proof Δ (Seal.check (snapshot k p b) tape (size tape) u (Facts.pt w .zero) m)) :
    Proof Δ (atomChecked k N p b table log labels tape w u m) := by
  let v := Env.extended false w u
  let f : Term n := joinCode 1 .zero .one
  have left := firstPoint (Δ := Δ) w u
  have right := shiftPoint (Δ := Δ) w u .zero
  have stamp := (mapOne .leftCode (mapOne .rightCode (Inputs.value point))).eqTrans (Seal.Match.stampAt _ _ _)
  have labelHit := (mapTwo Lists.lookup (.refl _) stamp).eqTrans hit
  have phys := TriggerDraw.shiftEdge left.symmEq right.symmEq edge
  have fact := Ledger.Facts.changeMember left.symmEq right.symmEq (Member.sealed (x := m) labelHit)
  have lit : Proof Δ (archived k N table p b log (size log) v f m (Depth.atom v f m)) :=
    Parametric.make (.conjIntro (Nested.positive (by decide)) (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))
  have req : Proof Δ (Seal.requiredAt labels tape (size tape) (snapshot k p b) u (Facts.pt w .zero) m) :=
    .impIntro (.impIntro (PRA.under _ (PRA.under _ checked)))
  exact .conjIntro (.conjIntro lit (.conjIntro (.conjIntro
    (Ledger.Physical.leaf (by decide) (Ledger.Physical.membership phys))
    (TreeCheck.leaf (by decide) (Ledger.memberEntry (.conjLeft (.conjRight phys)) fact)))
    (Deep.graphLeaf (by decide)))) (Seal.Graph.emit (Seal.Graph.move left.symmEq right.symmEq req))

def opposed (k : Nat) (labels tape N p b table log key F xs w x c : Term n) :=
  let more := pairTape k N p b tape w x c F
  let next := snoc (snoc labels .zero) .zero
  let P := Series.logAt k N p b .zero 2
  let B := Series.body k N p b .zero 2
  let u := lhs x
  let m := pairProof k N p b u (Facts.pt w .zero) (pair (lhs (rhs (rhs x))) (lhs (rhs (lhs c))))
  Formula.conj (pairResult k labels tape N p b table log key F xs w x c)
    (.conj (atomChecked k N P B table log next more w u m)
      (certified k N table P B log next (Env.extended false w u) (Exit.neg (joinCode 1 .zero .one))
        (rhs (rhs (rhs x))) (rhs (rhs (lhs c)))))

set_option maxHeartbeats 1200000 in
def oppose (h : Proof Δ (rightData k labels tape N p b table log key F xs w x c)) :
    Proof Δ (opposed k labels tape N p b table log key F xs w x c) := by
  have pair₀ := runPair h
  have out := Proof.conjLeft pair₀
  have old := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight out)))
  have atKey := Proof.conjRight (Proof.conjRight old)
  have reply := Proof.conjRight pair₀
  have edge := Proof.conjRight (Proof.conjLeft reply)
  exact .conjIntro pair₀ (.conjIntro
    (emitLeaf N table log (.conjLeft atKey) (.conjLeft (.conjRight atKey)) (.conjLeft edge) (.conjRight reply))
    (.conjRight (.conjRight edge)))

def opposeLaw (k : Nat) (labels tape N p b table log key F xs w x c : Term n) :=
  Formula.imp (rightData k labels tape N p b table log key F xs w x c)
    (opposed k labels tape N p b table log key F xs w x c)

def opposeInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (opposeLaw k (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (oppose (.logical (.premise .zero)))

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
