import TimeTravelZF.BoundaryTableNestedReturnRead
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

namespace ReturnCode

def answer (k : Nat) (N table p b log labels w f q : Term n) :=
  let value := fst (snd (snd q))
  let code := snd (snd (snd q))
  Formula.conj (.eq (fst q) w) (.conj (.eq (fst (snd q)) f)
    (.conj (verified k N table p b log w f value code)
      (TreeCheck.ok labels (snapshot k p b) code)))

def extract (eq : Proof Δ (.eq q (pair w (pair f (pair x z)))))
    (old : Proof Δ (verified k N table p b log w f x z))
    (ledger : Proof Δ (TreeCheck.ok labels (snapshot k p b) z)) :
    Proof Δ (answer k N table p b log labels w f q) := by
  have tail := (mapOne .rightCode eq).eqTrans (pairFields.right _ _)
  have payload := (mapOne .rightCode tail).eqTrans (pairFields.right _ _)
  have value := (mapOne .leftCode payload).eqTrans (pairFields.left _ _)
  have code := (mapOne .rightCode payload).eqTrans (pairFields.right _ _)
  refine .conjIntro ((mapOne .leftCode eq).eqTrans (pairFields.left _ _))
    (.conjIntro ((mapOne .leftCode tail).eqTrans (pairFields.left _ _)) (.conjIntro (.conjIntro ?_ ?_) ?_))
  · exact Parametric.changeCert code (Parametric.relabel (.refl _) (.refl _) value.symmEq (.conjLeft old))
  · exact (mapTwo (paramCourse Ledger.Physical.step) code (.refl _)).eqTrans (.conjRight old)
  · exact (mapTwo (paramCourse TreeCheck.step) code (.refl _)).eqTrans ledger

def memo (k : Nat) (pol : Program 3) (g i x p b log pc w y : Term n) :=
  carry (Batch.Mixed.reg k pol g i) p b log pc w (bodyArg x) (firstArg x) (secondArg x) y

def start (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x p b table log pc labels w y shelf ctx xs cs : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  request k init rest decide scanner a i x p b table log labels w
    (memo k pol g i x p b log pc w y) shelf ctx xs cs

def stop (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x p b table log pc labels w y shelf : Term n) :=
  let g := SourceBudget.input k a
  let N := (header g).budget
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 4 i)
  let c := bodyArg x
  let out := finalLog k pol g i log pc w c src
  let parent := Nested.Right.moved k (Batch.Mixed.callerPage k N p b) w
  let q := Block.queued k init rest decide g (Ordinary.bump 4 i)
  let F := Term.unary TriggerKeys.insertKey (pair (firstArg x) (pair (secondArg x) c))
  Formula.conj (Active.result k init rest decide scanner a i (pt w (firstArg x)) p b table log pc labels w c
      (memo k pol g i x p b log pc w y) shelf)
    (answer k N table dst.log dst.board out (labelsAfter labels w c) parent F (.binary (program k) g q))

def law (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x p b table log pc labels w y shelf ctx xs cs : Term n) :=
  Formula.imp (start k init rest decide scanner a i x p b table log pc labels w y shelf ctx xs cs)
    (stop k init rest decide scanner a i x p b table log pc labels w y shelf)

def deliver (a i x p b table log pc labels w y shelf ctx xs cs : Term n) :
    Proof Δ (law k init rest decide scanner a i x p b table log pc labels w y shelf ctx xs cs) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let h := memo k pol g i x p b log pc w y
  let P := start k init rest decide scanner a i x p b table log pc labels w y shelf ctx xs cs
  have post := Proof.impElim (PRA.under P (finish (Δ := Δ) (init := init) (rest := rest)
    (decide := decide) (scanner := scanner) (k := k) a i x p b table log pc labels w h shelf ctx xs cs))
    (.logical (.premise .zero))
  have done := Proof.conjLeft post
  have block := Proof.conjLeft (Proof.conjRight done)
  have exitEq := Proof.conjRight (Proof.conjRight block)
  have read := mapTwo (program k) (Proof.refl g) exitEq
  refine .impIntro (.conjIntro done ?_)
  refine extract (read.eqTrans ?_) (.conjLeft (.conjRight post)) (.conjRight (.conjRight post))
  exact equation k g (Batch.Mixed.reg k pol g i) (Batch.Mixed.reg k pol g (.unary .succ i))
    (Batch.Mixed.reg k pol g (Ordinary.bump 2 i)) p b log pc w (bodyArg x) (firstArg x) (secondArg x)
    (Batch.Mixed.reg k pol g (Ordinary.bump 4 i)) (Batch.Mixed.reg k pol g (Ordinary.bump 3 i))
    (pt w (firstArg x)) (Batch.Mixed.call k (header g).budget p b)
    (Support.Check.Origin.label (bodyArg x) (Env.obj w)) y

def deliverInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (law k init rest decide scanner (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact deliver _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end ReturnCode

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
