import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossBoth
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
namespace Answer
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

def zeroMax (x : Term n) : Proof Δ (.eq (larger .zero x) x) := by
  have reduced := mapThree .ifZero (subZero (Δ := Δ) x) (.refl .zero) (.refl x)
  refine reduced.eqTrans ?_
  refine casesOf (P := .eq x .zero) (Q := .eq x (.unary .succ (.unary .pred x))) (zeroCases x) ?_ ?_
  · have h : Proof (Formula.eq x .zero :: Δ) (.eq x .zero) := assumeEq
    exact (mapThree .ifZero h (.refl _) (.refl _)).eqTrans ((zeroBranch _ _).eqTrans h.symmEq)
  · exact (mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans (succBranch _ _ _)

def cost (f : Term n) :
    Proof Δ (.eq (Denials.rank (target f)) (Denials.rank f)) := by
  have roof := Seal.Regular.atomicCost (Δ := Δ) .zero (.numeral 2)
  have h := (Denials.binderRank (Δ := Δ) 0 (targetJoin Seal.Back.roofFormula f)).eqTrans
    (Denials.pairRank Seal.Back.roofFormula f)
  exact h.eqTrans ((mapThree .ifZero (mapTwo .sub (.refl _) roof) roof (.refl _)).eqTrans (zeroMax _))

def allowance (safe : Proof Δ (Safe.collection N (snapshot k p b) t r)) :
    let w := Annotation.frame t
    Proof Δ (Internal.lower (Merge.cap (travelData k N p b w)) (required (Exit.neg (target (matrix w))))) := by
  let w := Annotation.frame t
  let f := matrix w
  have info := Proof.conjRight safe
  have fit := Proof.conjRight (Proof.conjRight (Proof.conjLeft info))
  have funds := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight info)))
  have weight := Support.Check.Origin.Weight.matrix TriggerKeys.swapFirst fit
  have rank := (Denials.negRank (Δ := Δ) (target f)).eqTrans (mapOne .succ ((cost f).eqTrans weight.symmEq))
  have need := replaceBound (.refl _) (mapOne .succ (mapOne .succ rank.symmEq)) funds
  have cap : Proof Δ (.eq (Merge.cap (travelData k N p b w)) (.unary .pred N)) :=
    mapOne .pred ((mapOne Machine.Trip.credit (pairFields.left _ _)).eqTrans (Reserve.amount _ _ _ _))
  exact replaceBound cap.symmEq (.refl _) (prevAllowance need)

def negative (w : Term n) := Exit.neg (target (matrix w))

def copyAt (k : Nat) (N p b w c : Term n) :=
  Nested.Right.run k (debit b) (travelData k N p b w) c

def refutation (k : Nat) (N p b t u c : Term n) :=
  let w := Annotation.frame t
  let d := copyAt k N p b w c
  let g := negative w
  Path.Retain.rebuild .zero (recipient k b w u) g (ProofTree.Move.proofAt d) d .zero (denialEnv k b t u) g

def denied (k : Nat) (N table p b log L t u c P B : Term n) :=
  let w := Annotation.frame t
  let d := copyAt k N p b w c
  certified k N table P B log L (recipient k b w u) (negative w)
    (ProofTree.Move.proofAt d) (refutation k N p b t u c)

def copyDenial (L : Term n)
    (safe : Proof Δ (Safe.collection N (snapshot k p b) t r))
    (cmp : Proof Δ (denialMatch k N p b t u))
    (pages : Proof Δ (.eq P (savedPage p (debit b))))
    (boardEq : Proof Δ (.eq B (joined k N p b (Annotation.frame t))))
    (tree : Proof Δ (archived k N table p b log (size log)
      (Env.extended false (ProofTree.Context.resume t) u) (negative (Annotation.frame t)) x c)) :
    Proof Δ (denied k N table p b log L t u c P B) := by
  let w := Annotation.frame t
  let a := keyRecord k N w
  have moved := Nested.Right.repeatDraw .zero 1 (Nested.pay tree)
  have copied := Nested.Right.copyTreeInPRA (debit b) a (Return.marker k N p (debit b))
    a (prior w) (rep w) moved (allowance safe)
  have result := Path.Retain.PhysicalReturn.rebuildValid (t := .zero) (h := .zero) cmp copied
  have next := Nested.change pages boardEq result
  exact .conjIntro next (Service.Least.Initial.negativeGuards L next)

def copyLaw (k : Nat) (N table p b log L t r u x c P B : Term n) :=
  Formula.imp (Safe.collection N (snapshot k p b) t r)
    (.imp (denialMatch k N p b t u)
    (.imp (.eq P (savedPage p (debit b)))
    (.imp (.eq B (joined k N p b (Annotation.frame t)))
    (.imp (archived k N table p b log (size log)
      (Env.extended false (ProofTree.Context.resume t) u) (negative (Annotation.frame t)) x c)
      (denied k N table p b log L t u c P B)))))

def copyInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (copyLaw k (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact copyDenial _ (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end Answer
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
