import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossEmit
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
namespace Driver
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Support.Check (rep)
open Collection.Service (modeCode modeEq)
variable {args vals certs origin : Term n} {other alternate : Program 3}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

def hold : Program 3 :=
  Program.pairCode.apply₂ (constNat 3 19)
    (Program.pairCode.apply₂ (Program.pairCode.apply₂ (Program.rightCode.apply₁ (.proj 0)) (.zero 3)) queuePart)

def holdEq (i u v q g : Term n) :
    Proof Δ (.eq (.ternary hold (pair i u) (pair v q) g) (tagged 18 (pair (pair u .zero) q))) := by
  let σ := Generate.triple (pair i u) (pair v q) g
  have old := (unaryComp .rightCode (.proj 0) σ (show Proof Δ (.eq (.app (.proj 0) σ) (pair i u)) from .equation (.proj 0 σ))).eqTrans
    (pairFields.right _ _)
  exact binaryComp .pairCode _ _ σ (numeralEquation _ _)
    (binaryComp .pairCode _ _ σ (binaryComp .pairCode _ _ σ old (.equation (.zero σ))) (queueEq _ _ (.refl _)))

def bypassThree (yes no : Program 3) (i v g : Term n)
    (test : Proof Δ (.eq (.unary modeCode q) (.numeral 5))) :
    Proof Δ (.eq (.ternary (Left.onThree yes no) i (pair v q) g) (.ternary no i (pair v q) g)) := by
  let σ := Generate.triple i (pair v q) g
  have h := (unaryComp modeCode queuePart σ (queueEq (Δ := Δ) i g (.refl _))).eqTrans test
  have a := (unaryComp .pred _ σ h).eqTrans (predSucc (.numeral 4))
  have b := (unaryComp .pred _ σ a).eqTrans (predSucc (.numeral 3))
  have tail := ternaryComp .ifZero Ticket.third yes no σ (Ticket.reduce (d := 2) i v g test) (.refl _) (.refl _)
  exact (ternaryComp .ifZero _ no _ σ b (.refl _) tail).eqTrans
    ((succBranch _ _ _).eqTrans (succBranch _ _ _))

def dispatch (k : Nat) := Left.routeAt k (Cutting.ticket k)
def response (k : Nat) := Left.Queue.route k hold

def send (k : Nat) (i v g : Term n)
    (test : Proof Δ (.eq (.unary modeCode q) (.numeral 5))) :
    Proof Δ (.eq (.ternary (Call.minEmit k (dispatch k)) i (pair v q) g)
      (Batch.Mixed.original (Command.issueDraw k (Generate.decode v).board (Permanent.roof .zero)))) :=
  (Service.Least.Routing.skipTwo (d := 2) _ _ _ _ _ test).eqTrans
    ((Ticket.skipFive _ _ _ _ _ test).eqTrans
      ((bypassThree _ _ _ _ _ test).eqTrans (Cutting.ticketEq _ _ _ _ _)))

def reply (k : Nat) (i u v g : Term n)
    (test : Proof Δ (.eq (.unary modeCode q) (.numeral 5))) :
    Proof Δ (.eq (.ternary (Call.minReply k (response k)) (pair i u) (pair v q) g)
      (tagged 18 (pair (pair u .zero) q))) :=
  (Service.Least.Routing.skipTwo (d := 2) _ _ _ _ _ test).eqTrans
    ((Ticket.skipFive _ _ _ _ _ test).eqTrans
      ((bypassThree _ _ _ _ _ test).eqTrans (holdEq _ _ _ _ _)))

def tailAt (k : Nat) (rest : Program 3) := switchAt 19 (emitTripAt k) rest

open Service.Least.Drawing

def skipOpcode (yes no : Program 3) (i v g u q : Term n) :
    let x := tagged 18 (pair (pair u .zero) q)
    Proof Δ (.eq (.ternary (Opcode.choose yes no) i (pair v x) g) (.ternary no i (pair v x) g)) := by
  let x := tagged 18 (pair (pair u .zero) q)
  let σ := TreeScan.input i (pair v x) g
  have computed := Test.termEq (Δ := Δ) σ (Commute.delta (Prepare.instruction (snd (.var 1))) (.numeral 26))
  simp only [Commute.delta,Prepare.instruction,WidthScan.opcode,TreeScan.instr,TreeScan.fields,hd,fst,snd,
    Term.subst_binary,Term.subst_unary,substNum,Term.subst] at computed
  have e := rightField (Proof.refl (Δ := Δ) (pair v x))
  have word := rightField (leftField (rightField e))
  have h := (mapOne .leftCode ((mapOne .pred word).eqTrans predZero)).eqTrans Internal.leftZero
  have j := (mapOne .leftCode ((mapOne .rightCode h).eqTrans TimeTravelZF.Inaccessible.Deduction.Target.rightZero)).eqTrans Internal.leftZero
  have op := (mapOne .leftCode ((mapOne .pred j).eqTrans predZero)).eqTrans Internal.leftZero
  have miss : Proof Δ (Formula.eq (Prepare.instruction (snd (pair v x))) (.numeral 26)).neg :=
    .impIntro (.impElim (Anchor.distinct 0 26 (by decide)) ((PRA.under _ op.symmEq).eqTrans assumeEq))
  exact (ternaryComp .ifZero Opcode.test yes no σ computed (.refl _) (.refl _)).eqTrans (Path.no miss _ _)

def command (k : Nat) (rest : Program 3) (i v g u q : Term n) :
    let x := pair (pair u .zero) q
    Proof Δ (.eq (.ternary (Block.tickets k (Service.emitAt k (Call.requestAt k (dispatch k) (tailAt k rest))))
      i (pair v (tagged 18 x)) g) (.ternary (emitTripAt k) i (pair v (tagged 18 x)) g)) :=
  (Dispatch.skip (j := 18) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 18) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 18) (a := 13) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 18) (a := 14) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 18) (a := 8) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 18) (a := 5) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 18) (a := 6) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 18) (a := 3) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 18) (a := 9) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 18) (a := 10) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 18) (a := 16) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 18) (a := 17) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 18) (a := 4) (by decide) _ _ _ _ _ _).eqTrans
    ((skipOpcode _ _ _ _ _ _ _).eqTrans (hit 18 _ _ _ _ _ _))))))))))))))

end Driver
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
