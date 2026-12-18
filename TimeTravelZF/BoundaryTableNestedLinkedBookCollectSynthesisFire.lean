import TimeTravelZF.BoundaryTableNestedLinkedBookCollectMixedDiagonal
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

namespace Synthesis

def fireSplitLaw (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  let d := TreeScan.argument x
  let C := Join.context ctx (fst d) (snd d)
  let T := Join.trees w ctx xs cs (fst d) (snd d)
  let f := targetJoin (fst d) (snd d)
  Formula.imp (live k init (Service.emitAt k rest) (Service.update k fallback) scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled splitRule scanner x ctx) (.imp (ArithmeticReturn.checks log shelf ctx xs cs)
      (outcome k init rest fallback scanner a i table log labels w shelf C T f (Decode.branch pc x w ctx xs cs log shelf))))

def fireSplitProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (fireSplitLaw k init rest fallback scanner a i table pc x log labels w shelf ctx xs cs next) := by
  let P := live k init (Service.emitAt k rest) (Service.update k fallback) scanner a i table pc x log labels w shelf ctx xs cs next
  let Q := TreeScan.enabled splitRule scanner x ctx
  let R := ArithmeticReturn.checks log shelf ctx xs cs
  have pre : Proof (R :: Q :: P :: Δ) P := .logical (.premise (.succ (.succ .zero)))
  have en : Proof (R :: Q :: P :: Δ) Q := .logical (.premise (.succ .zero))
  have old : Proof (R :: Q :: P :: Δ) R := .logical (.premise .zero)
  have r := Proof.conjLeft pre
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight r))
  have chk := Proof.conjLeft (Proof.conjRight (Proof.conjRight pre))
  have nxt := (Proof.conjRight (Proof.conjRight (Proof.conjRight r))).eqTrans
    ((Schedule.selectEq _ _ _ _ _ _ _ _).symmEq.eqTrans (Join.command pc w xs cs log shelf en))
  have result := Proof.impElim (Proof.impElim (splitProof _ table _ _ log (size log) w ctx xs cs labels x)
    (.conjIntro rows (.conjIntro chk (.conjRight old)))) en
  exact .impIntro (.impIntro (.impIntro (dispatch pre
    (.conjIntro (.conjLeft result) (.conjIntro (.conjLeft old) (.conjRight result))) nxt)))

def fireSplitInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (fireSplitLaw k init rest fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact fireSplitProof _ _ _ _ _ _ _ _ _ _ _ _ _


def fireInstanceLaw (k : Nat) (init : Program 1) (rest fallback : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  let d := TreeScan.argument x
  let C := Thin.Instance.context ctx (fst d)
  let T := Thin.Instance.trees x w ctx xs cs
  let f := tagTerm 10 (fst d)
  Formula.imp (live k init (Service.emitAt k rest) (Service.update k fallback) Replace.scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled Inst.rule Replace.scanner x ctx) (.imp (ArithmeticReturn.checks log shelf ctx xs cs)
      (outcome k init rest fallback Replace.scanner a i table log labels w shelf C T f (Decode.branch pc x w ctx xs cs log shelf))))

def fireInstanceProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (fireInstanceLaw k init rest fallback a i table pc x log labels w shelf ctx xs cs next) := by
  let P := live k init (Service.emitAt k rest) (Service.update k fallback) Replace.scanner a i table pc x log labels w shelf ctx xs cs next
  let Q := TreeScan.enabled Inst.rule Replace.scanner x ctx
  let R := ArithmeticReturn.checks log shelf ctx xs cs
  have pre : Proof (R :: Q :: P :: Δ) P := .logical (.premise (.succ (.succ .zero)))
  have en : Proof (R :: Q :: P :: Δ) Q := .logical (.premise (.succ .zero))
  have old : Proof (R :: Q :: P :: Δ) R := .logical (.premise .zero)
  have r := Proof.conjLeft pre
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight r))
  have chk := Proof.conjLeft (Proof.conjRight (Proof.conjRight pre))
  have nxt := (Proof.conjRight (Proof.conjRight (Proof.conjRight r))).eqTrans
    ((Schedule.selectEq _ _ _ _ _ _ _ _).symmEq.eqTrans (Thin.Instance.command pc w xs cs log shelf en))
  have passed := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft r))
  have diag := MixedDiagonal.reached passed
  have site := Proof.conjLeft (Proof.conjRight r)
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have result := Proof.impElim (Proof.impElim (Proof.impElim
    (instanceProof _ table _ _ log (size log) w ctx xs cs labels x)
    (.conjIntro rows (.conjIntro (.conjLeft data) (.conjIntro diag (.conjIntro (.conjLeft (.conjRight data)) en)))))
    chk) (Proof.conjRight old)
  exact .impIntro (.impIntro (.impIntro (dispatch pre
    (.conjIntro (.conjLeft result) (.conjIntro (.conjLeft old) (.conjRight result))) nxt)))

def fireInstanceInPRA (k : Nat) (init : Program 1) (rest fallback : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (fireInstanceLaw k init rest fallback (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact fireInstanceProof _ _ _ _ _ _ _ _ _ _ _ _ _


end Synthesis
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
