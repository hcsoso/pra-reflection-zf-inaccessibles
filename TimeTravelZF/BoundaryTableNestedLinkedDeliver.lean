import TimeTravelZF.BoundaryTableNestedLinkedInterval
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

def carry (k : Nat) (pol : Program 3) (g i x log pc w y ctx cs : Term n) :=
  let z := keyAt x ctx cs
  ReturnCode.carry (Batch.Mixed.reg k pol g i) (Shelf.saved z) (trip (header g).budget z)
    log pc w (bodyArg x) (firstArg x) (secondArg x) y

def entry (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x table log pc labels w y shelf ctx xs cs : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let data := carry k pol g i x log pc w y ctx cs
  Formula.conj (start k init rest decide scanner a i x table log labels w data shelf ctx xs cs)
    (.conj (Internal.lower (header g).budget (amountAt (keyAt x ctx cs))) (.eq (Env.nums w) .zero))

def exitAt (k : Nat) (init : Program 1) (rest decide : Program 3)
    (a i x table log pc labels w y ctx cs : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 4 i)
  let code := Block.queued k init rest decide g (Ordinary.bump 4 i)
  let c := bodyArg x
  let out := finalLog k pol g i log pc w c src
  let env := Nested.Right.moved k (Shelf.saved (keyAt x ctx cs)) w
  Formula.conj (post k init rest decide a i x w (carry k pol g i x log pc w y ctx cs) ctx cs)
    (ReturnCode.answer k (header g).budget table dst.log dst.board out
      (labelsAfter labels w c) env (targetAt x) (.binary (ReturnCode.direct k) g code))

def deliver (pre : Proof Δ (entry k init rest decide scanner a i x table log pc labels w y shelf ctx xs cs)) :
    Proof Δ (exitAt k init rest decide a i x table log pc labels w y ctx cs) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let z := keyAt x ctx cs
  let v := Shelf.saved z
  let q := trip (header g).budget z
  let reg := fun m => Batch.Mixed.reg k pol g (Ordinary.bump m i)
  have done := play (Proof.conjLeft pre)
  have pairTrees := activate pc (Proof.conjLeft pre) (Proof.conjLeft (Proof.conjRight pre))
  have joint := unite pairTrees (Proof.conjRight (Proof.conjRight pre))
  have h := Proof.conjRight done
  have h₂ := Proof.conjRight h
  have ends := Proof.conjLeft (Proof.conjRight h₂)
  have arrows := between (Proof.conjLeft done) (Proof.conjLeft h) ends
  have proof := Edges.pack (Proof.conjLeft joint) (Proof.conjLeft arrows) (Proof.conjRight arrows)
    (Proof.conjRight joint)
  have read := (mapTwo (ReturnCode.direct k) (Proof.refl g) (Proof.conjLeft h₂)).eqTrans
    (ReturnCode.directEq k g (reg 0) (reg 1) (reg 2) v q log pc w (bodyArg x)
      (firstArg x) (secondArg x) (reg 4) (reg 3) (pt w (firstArg x)) (Block.sendLink z)
      (Support.Check.Origin.label (bodyArg x) (Env.obj w)) y)
  exact .conjIntro done (ReturnCode.extract read proof (Source.ledger _ _ _ _ (.conjRight joint)))

def delivery (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x table log pc labels w y shelf ctx xs cs : Term n) :=
  Formula.imp (entry k init rest decide scanner a i x table log pc labels w y shelf ctx xs cs)
    (exitAt k init rest decide a i x table log pc labels w y ctx cs)

def deliverInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (delivery k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (deliver (.logical (.premise .zero)))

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
