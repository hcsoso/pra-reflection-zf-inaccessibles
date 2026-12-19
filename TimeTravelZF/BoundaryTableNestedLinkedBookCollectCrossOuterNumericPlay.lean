import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterForwardRun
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
def accept {d₁ : Nat} (yes no : Program 3) (i v g pc w xs cs log shelf : Term n)
    (cell : Proof Δ (WidthScan.atom d₁ x)) :
    let q := Decode.branch pc x w ctx xs cs log shelf
    Proof Δ (.eq (.ternary (choose d₁ yes no) i (pair v q) g) (.ternary yes i (pair v q) g)) := by
  let q := Decode.branch pc x w ctx xs cs log shelf
  let σ := TreeScan.input i (pair v q) g
  have computed := Test.termEq (Δ := Δ) σ (Commute.delta (Prepare.instruction (snd (.var 1))) (.numeral d₁))
  simp only [Commute.delta,Prepare.instruction,WidthScan.opcode,TreeScan.instr,TreeScan.fields,hd,fst,snd,
    Term.subst_binary,Term.subst_unary,substNum,Term.subst] at computed
  have e := rightField (Proof.refl (Δ := Δ) (pair v q))
  have word := rightField (leftField (rightField e))
  have op := (mapOne .leftCode (mapOne .pred (mapOne .leftCode (mapOne .rightCode
      (mapOne .leftCode (mapOne .pred word)))))).eqTrans cell
  exact (ternaryComp .ifZero (test d₁) yes no σ computed (.refl _) (.refl _)).eqTrans (Path.yes op _ _)

def tickets (rest : Program 3) := choose 8 Block.roofTicket (choose 9 Block.roofTicket rest)

def issue {d : Nat} (rest : Program 3) (i v g pc w xs cs log shelf : Term n)
    (h : d = 8 ∨ d = 9) (op : Proof Δ (WidthScan.atom d x)) :
    let q := Decode.branch pc x w ctx xs cs log shelf
    Proof Δ (.eq (.ternary (tickets rest) i (pair v q) g)
      (Batch.Mixed.original (Command.issuePair (Generate.decode v).board .zero))) := by
  by_cases e : d = 8
  · subst d
    exact (accept _ _ i v g pc w xs cs log shelf op).eqTrans (Block.roofEq _ _ _ _)
  · have e₉ := h.resolve_left e
    subst d
    exact (skip (d₁ := 8) (by decide) _ _ i v g pc w xs cs log shelf op).eqTrans
        ((accept _ _ i v g pc w xs cs log shelf op).eqTrans (Block.roofEq _ _ _ _))

def result (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels shelf pc x w ctx xs cs : Term n) :=
  let g := SourceBudget.input k a
  let d := respond k fallback
  let pol := Block.policyAt k init (issuing k (tickets rest)) d
  let j := Term.unary .succ i
  let dst := Batch.Mixed.now k pol g j
  Formula.conj (Batch.Mixed.pairResult k pol g i)
    (.conj (Records.ready k init (Block.tickets k (issuing k (tickets rest))) (Block.updatesAt d) scanner
      a j table log shelf (padLabels labels 2))
    (.conj (holds k (padLabels labels 2) dst.log log shelf)
      (.eq (Block.queued k init (issuing k (tickets rest)) d g j)
        (.ternary fallback (pair i (Batch.Mixed.reg k pol g i))
          (pair (Batch.Mixed.reg k pol g j) (Decode.branch pc x w ctx xs cs log shelf)) g))))


/-- Once the forwarded action has been identified as a pair draw,
the history proof does not depend on the branch opcode. -/
def playWith
    (oldBranch : Proof Δ (Replay.active k init (issuing k (tickets rest)) (respond k fallback)
      scanner a i table pc x log labels w shelf ctx xs cs))
    (output : Proof Δ (outputs k init (tickets rest) fallback
      (SourceBudget.input k a) i pc x w ctx xs cs log shelf))
    (draw : ∀ (i v g : Term n), Proof Δ
      (.eq (.ternary (tickets rest) i (pair v (Decode.branch pc x w ctx xs cs log shelf)) g)
        (Batch.Mixed.original (Command.issuePair (Generate.decode v).board .zero)))) :
    Proof Δ (result k init rest fallback scanner a i table log labels shelf pc x w ctx xs cs) := by
  have pre := Proof.conjLeft (Replay.recover oldBranch)
  let g := SourceBudget.input k a
  let d := respond k fallback
  let pol := Block.policyAt k init (issuing k (tickets rest)) d
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  have r := Proof.conjLeft pre
  have old := Proof.conjLeft r
  have cur := Proof.conjLeft old
  have passed := Proof.conjLeft cur
  have clock := Proof.conjRight cur
  have sync := Proof.conjRight clock
  have entry := Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjRight r)))
  have cmd := (Proof.conjLeft output).eqTrans (draw _ _ _)
  have state := Batch.Mixed.reached passed
  have step := Batch.Mixed.pairRun passed (Proof.conjLeft state) cmd (Ordinary.live entry)
  have records := skipPair step (Proof.conjRight old)
  have len := Proof.conjLeft sync
  have safe := Proof.conjRight sync
  have extended : Proof Δ (Safe.valid k (header g).budget src.log src.board (padLabels labels 2) log) :=
    .conjIntro (.conjLeft safe) (SetLog.advance (fun h => h) (fun hit => padKeep 2 hit) (.conjRight safe))
  have growLabels : Ledger.Extends (rise labels) (rise (padLabels labels 2)) := by
    simp only [padLabels,Travel.snoc,TreeScan.push,rise,Term.rename_binary,Term.rename_zero]
    intro Γ j u h
    exact padKeep 2 h
  have book : Proof Δ (holds k (padLabels labels 2) dst.log log shelf) := by
    refine Book.grow ?_ growLabels len (.conjRight (.conjRight (.conjLeft state))) (.conjRight (.conjRight old))
      (.conjLeft (.conjRight pre))
    intro A j u slot
    exact pairSlot (PRA.under A step) slot
  have eq := (Labels.padded 2 len).eqTrans (doubleClock step).symmEq
  exact .conjIntro step (.conjIntro (.conjIntro (.conjIntro (.conjLeft step)
    (.conjIntro (Labels.pairTape (.conjLeft clock) cmd step) (.conjIntro eq (Safe.pairStep step extended)))) records)
    (.conjIntro book (.conjRight output)))


def play {d : Nat} (h : d = 8 ∨ d = 9)
    (oldBranch : Proof Δ (Replay.active k init (issuing k (tickets rest)) (respond k fallback)
      scanner a i table pc x log labels w shelf ctx xs cs))
    (shape : Proof Δ (.eq x (unaryCell d b ctx l))) :
    Proof Δ (result k init rest fallback scanner a i table log labels shelf pc x w ctx xs cs) :=
  playWith oldBranch (numeric h oldBranch shape)
    (fun i v g => issue rest i v g pc w xs cs log shelf h (opcode shape))

def playLaw (k d : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs b l : Term n) :=
  Formula.imp (Replay.active k init (issuing k (tickets rest)) (respond k fallback)
      scanner a i table pc x log labels w shelf ctx xs cs)
    (.imp (.eq x (unaryCell d b ctx l))
      (result k init rest fallback scanner a i table log labels shelf pc x w ctx xs cs))

def playInPRA (k d : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (h : d = 8 ∨ d = 9) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (playLaw k d init rest fallback scanner (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (play h (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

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
