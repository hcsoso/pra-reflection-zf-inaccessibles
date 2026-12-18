import TimeTravelZF.BoundaryTableNestedLinkedBookCollectThin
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

namespace Unary
variable {next : Term n} {op : Program 2}

def readTree (old : Proof Δ (Parametric.valid op N p s log y f x c))
    (ok : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.check labels s y f x (TreeCheck.value labels s (lhs c))
      (TreeCheck.value labels s (rhs c))) := by
  have e := (mapTwo (paramCourse TreeCheck.step) (Proof.conjLeft old).symmEq (.refl (pair labels s))).eqTrans ok
  rw [← TreeCheck.inst]
  exact (Inputs.Test.correct _ TreeCheck.free).take
    ((TreeCheck.equation _ _ _ _ _ _ _ _).symmEq.eqTrans e)

def splitChecks (old : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (chk : Proof Δ (checks labels (snapshot k p b) ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 9 d))) :
    Proof Δ (checks labels (snapshot k p b) (TreeScan.push (fst d) (TreeScan.push (snd d) ctx))
      (Schedule.splitRows ctx d xs) (Schedule.splitRows ctx d cs)) := by
  have tree := Proof.conjLeft (Shelf.select old hit)
  have ph := Head.read tree (Ledger.Physical.select (Proof.conjLeft chk) hit)
  have tr := readTree tree (TreeCheck.select (Proof.conjRight chk) hit)
  have u := Proof.impElim (Proof.conjLeft (Proof.conjRight ph)) (headEq _ _)
  have v := Proof.impElim (Proof.conjLeft (Proof.conjRight tr)) (headEq _ _)
  exact .conjIntro
    (Ledger.Physical.add (Ledger.Physical.add (.conjLeft chk) (.conjRight u)) (.conjLeft u))
    (TreeCheck.add (TreeCheck.add (.conjRight chk) (.conjRight v)) (.conjLeft v))

def unpacked (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs : Term n) :=
  let d := TreeScan.argument x
  live k init (emitAt rest) (Shared.update k (decideAt decide)) scanner a (.unary .succ i)
    table pc (lhs x) log (padLabels labels 2) w shelf (TreeScan.push (fst d) (TreeScan.push (snd d) ctx))
    (Schedule.splitRows ctx d xs) (Schedule.splitRows ctx d cs)
    (.unary Schedule.selectCode (Schedule.unpackBranch pc x w ctx xs cs log shelf))

def unpack
    (old : Proof Δ (live k init (emitAt rest) (Shared.update k (decideAt decide)) scanner
      a i table pc x log labels w shelf ctx xs cs next))
    (enabled : Proof Δ (TreeScan.enabled unpackRule scanner x ctx)) :
    Proof Δ (unpacked k init rest decide scanner a i table pc x log labels w shelf ctx xs cs) := by
  have parts := unpackElim enabled
  have shape := Proof.conjLeft parts
  have hit := Links.memberBridge (Proof.conjLeft (Proof.conjRight parts))
  have site := Proof.conjLeft (Proof.conjRight (Proof.conjLeft old))
  have frame := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have fit := WidthScan.unpackPart (WidthScan.change shape (.refl _) (Proof.conjLeft (Proof.conjRight frame)))
  have out := advance old (Thin.unpackCmd _ _ _ _ _ _ shape)
  have pulse := Proof.conjLeft out
  have localChild := descend site shape (Proof.conjLeft pulse) fit (Proof.conjRight (Proof.conjRight parts))
  have rows := Proof.conjRight out
  have saved := Proof.conjRight pulse
  exact .conjIntro (.conjIntro (.conjLeft saved) (.conjIntro localChild
    (.conjIntro (Thin.openPair (.conjLeft rows) hit) (Schedule.selectEq _ _ _ _ _ _ _ _))))
    (.conjIntro (.conjLeft (.conjRight saved)) (.conjIntro
      (splitChecks (.conjLeft rows) (.conjRight rows) hit)
      (.conjRight (.conjRight saved))))

def inserted
    (old : Proof Δ (live k init (emitAt rest) (Shared.update k (decideAt decide)) scanner
      a i table pc x log labels w shelf ctx xs cs next))
    (enabled : Proof Δ (TreeScan.enabled insertedRule scanner x ctx)) :
    Proof Δ (child k init rest decide scanner a i table pc x log labels w shelf ctx xs cs) := by
  have details := insertedElim enabled
  have cell := Proof.conjLeft (Proof.conjRight details)
  let t := tl (tl ctx)
  have diag : Proof Δ (Travel.sub t t) := .conjLeft (diagonalLaw.prove diagonalRules t .zero .zero)
  have inc : Proof Δ (Travel.sub (withoutSecond ctx) ctx) :=
    (mapTwo Lists.included (.refl _) (Proof.conjLeft details)).eqTrans
      (subCons (memHead _ _) (Travel.weaken (hd ctx) (Travel.weaken (hd (tl ctx)) diag)))
  have eq : Proof Δ (.eq (TreeScan.argument x) (withoutSecond ctx)) :=
    (mapOne .rightCode (mapOne .pred (mapOne .leftCode (mapOne .rightCode
      (mapOne .leftCode (mapOne .pred cell)))))).eqTrans (cellArgument _ _ _ _ _ _)
  exact step old (cell.eqTrans (mapTwo .nodeCode
    (mapTwo .pairCode (.refl .one) (mapTwo .pairCode (mapTwo .nodeCode (.refl _) eq.symmEq)
      (.refl _))) (.refl _))) ((mapTwo Lists.included eq (.refl _)).eqTrans inc)
    ((mapTwo (TreeScan.checkAt scanner) (.refl _) eq).eqTrans (.conjRight (.conjRight details)))

def unpackLaw (k : Nat) (init : Program 1) (rest decide scanner test : Program 3) : Formula 0 :=
  (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.imp
    (live k init (emitAt rest) (Shared.update k (decideAt decide)) scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
    (.imp (TreeScan.enabled test scanner (.var 8) (.var 3))
      (unpacked k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1)))))))))))))))))

def unpackInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof [] (unpackLaw k init rest decide scanner unpackRule) := by
  unfold unpackLaw
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (unpack (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def insertedInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof [] (law k init rest decide scanner insertedRule) := by
  unfold law
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (inserted (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

end Unary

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
