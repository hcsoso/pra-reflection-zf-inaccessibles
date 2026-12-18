import TimeTravelZF.BoundaryTableNestedSourceRun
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

open ProofTree (inactive)
open Support.Check.Origin (leftHole rightHole)

def negative (ok : Proof Δ (archived k N table p b log bound y (Exit.neg f) x c)) :
    Proof Δ (TreeCheck.ok labels s c) := by
  refine (mapTwo (paramCourse TreeCheck.step) (.conjLeft ok) (.refl _)).eqTrans ?_
  exact TreeCheck.make _ _ (.conjIntro (TreeCheck.other (by decide) (by decide) (by decide)
    (by decide) (by decide)) (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))

def ledger (w u j l : Term n)
    (ok : Proof Δ (archived k N table p b log bound y (inner c) x z)) :
    Proof Δ (TreeCheck.ok labels s (proofCode w u j l c x z)) := by
  have kids := Proof.conjRight (Parametric.split ok)
  have L := negative (labels := labels) (s := s)
    (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (Proof.conjLeft kids))
  have R := negative (labels := labels) (s := s)
    (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (Proof.conjRight kids))
  refine TreeCheck.object (TreeCheck.combine ?_ (TreeCheck.combine ?_ ?_))
  · exact TreeCheck.leaf (by decide) (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact TreeCheck.leaf (by decide) (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact (mapTwo (paramCourse TreeCheck.step) (.conjLeft ok) (.refl _)).eqTrans
      (TreeCheck.combine L R)

def checkAt (k : Nat) (policy : Program 3) (g i p b log pc w c j l labels s : Term n) :=
  let N := (header g).budget
  let src := Batch.Mixed.now k policy g i
  let first := Batch.Mixed.now k policy g (.unary .succ i)
  let second := Batch.Mixed.now k policy g (Ordinary.bump 2 i)
  let v := Batch.Mixed.callerPage k N p b
  let q := Batch.Mixed.callerFields k N p b
  let z := width k src.board
  let h := size src.log
  let u := triggerFrame 3 w z c h
  let d := triggerFrame 4 w z c h
  let mid := nextLog k N log (leftHole c) first.log (debit first.board) pc u
  let y := commonFrame k v w z
  let value := evidencePair (valAt k N v pc u first) (valAt k N v pc d second)
  let cert₁ := retarget k N v q log (leftHole c) pc u y first
  let cert₂ := retarget k N v q mid (rightHole c) pc d y second
  let tree := TreeScan.node (Cert.header (inner c) value y .zero) cert₁ cert₂
  let parent := Nested.Right.moved k v w
  let arg := Merge.image k v z
  TreeCheck.ok labels s (proofCode parent arg j l c value tree)

def checked (target state : Term n)
    (done : Proof Δ (Active.result k init rest decide scanner a i x p b table log pc labels w c y shelf))
    (num : Proof Δ (.eq (Env.nums w) .zero)) :
    Proof Δ (checkAt k (Block.policyAt k init rest decide) (SourceBudget.input k a)
      i p b log pc w c j l target state) :=
  ledger _ _ _ _ (.conjRight (unite done num))

def complete (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x p b table log pc labels w y shelf ctx xs cs : Term n) :=
  let pol := Block.policyAt k init rest decide
  let g := SourceBudget.input k a
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 4 i)
  let c := bodyArg x
  Formula.imp (request k init rest decide scanner a i x p b table log labels w y shelf ctx xs cs)
    (.conj (Active.result k init rest decide scanner a i (pt w (firstArg x)) p b table log pc labels w c y shelf)
    (.conj (outputAt k pol g i p b table log pc w c (firstArg x) (secondArg x))
      (checkAt k pol g i p b log pc w c (firstArg x) (secondArg x)
        (labelsAfter labels w c) (snapshot k dst.log dst.board))))

def finish (a i x p b table log pc labels w y shelf ctx xs cs : Term n) : Proof Δ (complete k init rest decide scanner a i x p b table log pc labels w y shelf ctx xs cs) := by
  let P := request k init rest decide scanner a i x p b table log labels w y shelf ctx xs cs
  have h : Proof (P :: Δ) P := .logical (.premise .zero)
  have out := Proof.impElim (PRA.under P (run a i x p b table log pc labels w y shelf ctx xs cs)) h
  have num := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (Proof.conjRight (Proof.conjRight h))))))
  exact .impIntro (.conjIntro (.conjLeft out) (.conjIntro (.conjRight out)
    (checked _ _ (.conjLeft out) num)))

def finishInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (complete k init rest decide scanner (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
