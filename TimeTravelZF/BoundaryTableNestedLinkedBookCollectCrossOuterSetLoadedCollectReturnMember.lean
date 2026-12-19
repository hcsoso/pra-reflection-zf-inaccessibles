import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectReturnGraph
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

namespace Collect
open Ledger.Facts (pt)
open Support.Check (which)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open TreeScan.ClosedUse (form)
open Aux.Boundary (rawQ rawAnswer graph)
variable {args vals certs origin : Term n} {fallback : Program 3}

namespace CounterReturn
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge chargeEdge)


open Path.Retain
open Answer.PreserveRows (denialAtAny place)
open Aux.Replay (sourceGrade)

def memberItem (w j : Term n) := atomic w Seal.Back.roofFormula (Answer.member j)

def memEq : Proof Δ (.eq (form (.mem 0 2)) Seal.Back.roofFormula) := by
  let σ : Fin 2 → Term n := Fin.cases .zero (Fin.cases .zero Fin.elim0)
  exact fixedEq 1 (xs := σ) (binaryComp .pairCode _ _ σ (numeralEquation σ 0) (numeralEquation σ 2))

def memberAt
    (edge : Proof Δ (boundedEdge (snapshot k p b) y j))
    (flag : Proof Δ (.eq (Ledger.flagAt (snapshot k p b) j) .one))
    (right : Proof Δ (.eq (pt w .one) j)) :
    let v := Env.extended false w y
    Proof Δ (ok k N table p b log labels tape v (.mem 0 2) (memberItem v j)) := by
  let v := Env.extended false w y
  let s := snapshot k p b
  have loc := (SetReply.shiftPoint (Δ := Δ) w y .one).eqTrans right
  have lit := Answer.emitRoof N table log labels tape edge flag (SetReply.firstPoint w y) loc
  have dest := (mapTwo getDefault (Proof.refl (Δ := Δ) (Env.obj v))
    (ProofTree.rightField 1 .zero (.numeral 2))).eqTrans loc
  have eq := (mapOne .leftCode (mapTwo getDefault (.refl (dots s)) dest)).eqTrans flag
  have guard₀ : Proof Δ (MobilePair.Tree.ok k labels tape (size tape) s (memberItem v j).cert) := by
    refine MobilePair.Tree.make _ _ (.conjIntro ?_ (.conjIntro (ProofTree.inactive (by decide))
      (.conjIntro (ProofTree.inactive (by decide)) (ProofTree.inactive (by decide)))))
    exact .impIntro (.impIntro (.absurd (.impElim (.succNotZero .zero)
      ((PRA.under _ (PRA.under _ eq.symmEq)).eqTrans assumeEq))))
  exact Loaded.rename memEq.symmEq (.conjIntro (.conjLeft (.conjLeft lit))
    (.conjIntro (.conjRight (.conjLeft lit)) (.conjIntro guard₀ (.conjIntro
      (ArithmeticLeaf.packet Left.ReserveCheck.packetGuard (by decide))
      (ArithmeticLeaf.packet (Check.packetGuard k) (by decide))))))

def positive (k : Nat) (b w x c : Term n) :=
  let u := pointX x
  let y := pointY x
  let j := Merge.image k (debit b) (rep w)
  let v := recipient k b w u
  let g := graphItem k b w u y (witnessGraph x) (certGraph c)
  let z := Env.extended false v y
  Item.packAt v y (.conj (.mem 0 2) (graph 1 0 3))
    (Item.bothAt z (.mem 0 2) (graph 1 0 3) (memberItem z j) g)

def proveAnswer
    (diag : Proof Δ (Color.Checked.state (snapshot k P B)))
    (hit : Proof Δ (witnessAt k P B b w (pointY x)))
    (tree : Proof Δ (ok k N table P B log labels tape
      (Env.extended false (recipient k b w (pointX x)) (pointY x)) (graph 1 0 3)
      (graphItem k b w (pointX x) (pointY x) (witnessGraph x) (certGraph c)))) :
    Proof Δ (ok k N table P B log labels tape (recipient k b w (pointX x))
      (rawAnswer 0 1 2) (positive k b w x c)) := by
  let v := recipient k b w (pointX x)
  have obj := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) v))
  have pt₀ := (Env.readMap obj .one).eqTrans ((Env.next _ _ .zero).eqTrans (Env.first _ _))
  have self := Color.Checked.read (Proof.conjRight diag) (Proof.conjLeft (Proof.conjLeft hit))
  exact exIntro self (andIntro (memberAt (.conjLeft hit) (.conjRight hit) pt₀) tree)

end CounterReturn
end Collect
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
