import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastSignal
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

namespace Service
namespace Least
namespace Drawing
namespace Route
open Opcode
open Travel.Funding (terminal)
variable {other alternate fallback : Program 3} {next : Term n}

def bypass (yes no : Program 3) (i v g pc w xs cs log shelf : Term n)
    (cell : Proof Δ (.eq x (terminal 26 b ctx))) :
    let q := Decode.branch pc x w ctx xs cs log shelf
    Proof Δ (.eq (.ternary (Regular.Initial.choose yes no) i (pair v q) g) (.ternary no i (pair v q) g)) := by
  let q := Decode.branch pc x w ctx xs cs log shelf
  let σ := TreeScan.input i (pair v q) g
  have computed := Test.termEq (Δ := Δ) σ (Commute.delta (Prepare.instruction (snd (.var 1))) (.numeral 20))
  simp only [Commute.delta,Prepare.instruction,WidthScan.opcode,TreeScan.instr,TreeScan.fields,hd,fst,snd,
    Term.subst_binary,Term.subst_unary,substNum,Term.subst] at computed
  have e := rightField (Proof.refl (Δ := Δ) (pair v q))
  have word := rightField (leftField (rightField e))
  have op := (mapOne .leftCode (mapOne .pred (mapOne .leftCode (mapOne .rightCode
      (mapOne .leftCode (mapOne .pred word)))))).eqTrans (Opcode.opcode cell)
  exact (ternaryComp .ifZero Regular.Initial.test yes no σ computed (.refl _) (.refl _)).eqTrans (Path.no (.impIntro (.impElim (Anchor.distinct 26 20 (by decide)) ((PRA.under _ op.symmEq).eqTrans assumeEq))) _ _)

def send (k : Nat) (other rest : Program 3) (t : Aux.Num) :=
  Regular.Initial.send k other (Opcode.choose (Signal.requestCode t) rest)

def respond (k : Nat) (alternate fallback : Program 3) (A : Aux.F) (t : Aux.Num) :=
  Regular.Initial.respond k alternate (Opcode.choose (Signal.program k A t) fallback)

def execute (A : Aux.F) (t : Aux.Num)
    (old : Proof Δ (live k init (emitAt k (send k other rest t)) (update k (respond k alternate fallback A t))
      scanner a i table pc x log labels w shelf ctx xs cs next))
    (cell : Proof Δ (.eq x (terminal 26 b ctx))) :
    Proof Δ (instructions k init (send k other rest t) (respond k alternate fallback A t)
      A t a i log shelf w ctx xs cs (Decode.branch pc x w ctx xs cs log shelf)) := by
  have step := Controller.output (Opcode.queued old cell)
  refine Proof.conjIntro ((Proof.conjLeft step).eqTrans ?_) ((Proof.conjRight step).eqTrans ?_)
  · refine (Regular.Initial.emit3 k other _ _ _ _ _).eqTrans ?_
    refine (bypass _ _ _ _ _ pc w xs cs log shelf cell).eqTrans ?_
    refine (Opcode.select _ _ _ _ _ pc w xs cs log shelf cell).eqTrans ?_
    exact Signal.requestEq t _ _ _ pc x w ctx xs cs log shelf
  · refine (Regular.Initial.reply3 k alternate _ _ _ _ _).eqTrans ?_
    refine (bypass _ _ _ _ _ pc w xs cs log shelf cell).eqTrans ?_
    refine (Opcode.select _ _ _ _ _ pc w xs cs log shelf cell).eqTrans ?_
    exact Signal.read k A t _ _ _ _ pc x w ctx xs cs log shelf

end Route
end Drawing
end Least
end Service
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
