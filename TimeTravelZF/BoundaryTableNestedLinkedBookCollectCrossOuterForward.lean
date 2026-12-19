import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterQuoteCases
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
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
namespace Forward
variable {size left right : Term n} {d₀ : Nat}
def miss {j : Nat} (ne : d₀ ≠ j) (s u v l r : Term n)
    (cell : Proof Δ (.eq x (Stock.cellTerm size (tagTerm d₀ a) ctx left right))) :
    Proof Δ (Formula.eq x (Stock.cellTerm s (tagTerm j u) v l r)).neg := by
  let other := Stock.cellTerm s (tagTerm j u) v l r
  apply Proof.impIntro
  have eq := (PRA.under (Formula.eq x other) cell).symmEq.eqTrans (Proof.logical (.premise .zero))
  have key := mapOne .leftCode (mapOne .rightCode (mapOne .leftCode (mapOne .pred eq)))
  have tags := mapOne .leftCode (mapOne .pred key)
  exact .impElim (Anchor.distinct _ _ ne)
    ((WidthScan.tag _ _ _ _ _ _).symmEq.eqTrans (tags.eqTrans (WidthScan.tag _ _ _ _ _ _)))

def raw (h : 8 ≤ d₀) (pc w xs cs log shelf : Term n)
    (cell : Proof Δ (.eq x (Stock.cellTerm size (tagTerm d₀ a) ctx left right))) :
    Proof Δ (.eq (Schedule.choose pc x w ctx xs cs log shelf)
      (Decode.branch pc x w ctx xs cs log shelf)) := by
  refine (Path.no (miss (j := 2) (by omega) _ _ _ _ _ cell) _ _).eqTrans ?_
  refine (Path.no (miss (j := 0) (by omega) _ _ _ _ _ cell) _ _).eqTrans ?_
  refine (Path.no (miss (j := 1) (by omega) _ _ _ _ _ cell) _ _).eqTrans ?_
  refine (Path.no (miss (j := 3) (by omega) _ _ _ _ _ cell) _ _).eqTrans ?_
  refine (Path.no (miss (j := 4) (by omega) _ _ _ _ _ cell) _ _).eqTrans ?_
  refine (Path.no (miss (j := 6) (by omega) _ _ _ _ _ cell) _ _).eqTrans ?_
  exact Path.no (miss (j := 7) (by omega) _ _ _ _ _ cell) _ _

def readCell (cell : Proof Δ (.eq x (Stock.cellTerm size (tagTerm d₀ a) ctx left right))) :
    Proof Δ (.eq (TreeScan.instr x) (tagTerm d₀ a)) := by
  have head := (mapOne .leftCode (mapOne .pred cell)).eqTrans (headEq _ _)
  have key := (mapOne .rightCode head).eqTrans (pairFields.right _ _)
  exact (mapOne .leftCode key).eqTrans (pairFields.left _ _)

def arg (cell : Proof Δ (.eq x (Stock.cellTerm size (tagTerm d₀ a) ctx left right))) :
    Proof Δ (.eq (TreeScan.argument x) a) :=
  (mapOne .rightCode (mapOne .pred (readCell cell))).eqTrans (tailEq _ _)

def opcode (cell : Proof Δ (.eq x (Stock.cellTerm size (tagTerm d₀ a) ctx left right))) :
    Proof Δ (WidthScan.atom d₀ x) :=
  (mapOne .leftCode (mapOne .pred (readCell cell))).eqTrans (headEq _ _)

def queued (h : 8 ≤ d₀) (ne : d₀ ≠ 18) (nc : d₀ ≠ 19) {next : Term n}
    (old : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (cell : Proof Δ (.eq x (Stock.cellTerm size (tagTerm d₀ b) ctx left right))) :
    let g := SourceBudget.input k a
    Proof Δ (.eq (Block.queued k init rest decide g i) (Decode.branch pc x w ctx xs cs log shelf)) := by
  have op := opcode cell
  have pre := Proof.conjLeft old
  have sel := (Proof.conjRight (Proof.conjRight (Proof.conjRight pre))).eqTrans (raw h _ _ _ _ _ _ cell)
  exact (Proof.conjRight (Proof.conjRight (Proof.conjRight old))).eqTrans
    ((mapThree Prepare.router (.refl _) (.refl _) sel).eqTrans
      (Prepare.pass _ _ _ _ _ _ _ _ (WidthScan.other op (by omega)) (WidthScan.other op (by omega))))

def test (d₁ : Nat) : Program 3 := Test.term (Commute.delta (Prepare.instruction (snd (.var 1))) (.numeral d₁))

def choose (d₁ : Nat) (yes no : Program 3) := Program.ifZero.apply₃ (test d₁) yes no

def skip {d₁ : Nat} (ne : d₀ ≠ d₁) (yes no : Program 3) (i v g pc w xs cs log shelf : Term n)
    (cell : Proof Δ (WidthScan.atom d₀ x)) :
    let q := Decode.branch pc x w ctx xs cs log shelf
    Proof Δ (.eq (.ternary (choose d₁ yes no) i (pair v q) g) (.ternary no i (pair v q) g)) := by
  let q := Decode.branch pc x w ctx xs cs log shelf
  let σ := TreeScan.input i (pair v q) g
  have computed := Test.termEq (Δ := Δ) σ (Commute.delta (Prepare.instruction (snd (.var 1))) (.numeral d₁))
  simp only [Commute.delta,Prepare.instruction,WidthScan.opcode,TreeScan.instr,TreeScan.fields,hd,fst,snd,
    Term.subst_binary,Term.subst_unary,substNum,Term.subst] at computed
  have e := rightField (Proof.refl (Δ := Δ) (pair v q))
  have word := rightField (leftField (rightField e))
  have op := (mapOne .leftCode (mapOne .pred (mapOne .leftCode (mapOne .rightCode
      (mapOne .leftCode (mapOne .pred word)))))).eqTrans cell
  exact (ternaryComp .ifZero (test d₁) yes no σ computed (.refl _) (.refl _)).eqTrans (Path.no (.impIntro (.impElim (Anchor.distinct d₀ d₁ ne)
    ((PRA.under _ op.symmEq).eqTrans assumeEq))) _ _)


def skipBoth (reg least tail : Program 3) (i v g pc w xs cs log shelf : Term n)
    (cell : Proof Δ (WidthScan.atom d₀ x)) (nr : d₀ ≠ 20) (nl : d₀ ≠ 26) :
    let q := Decode.branch pc x w ctx xs cs log shelf
    Proof Δ (.eq (.ternary (Service.Regular.Initial.choose reg
        (Service.Least.Drawing.Opcode.choose least tail)) i (pair v q) g)
      (.ternary tail i (pair v q) g)) :=
  (skip nr reg _ i v g pc w xs cs log shelf cell).eqTrans
    (skip nl least tail i v g pc w xs cs log shelf cell)
end Forward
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
