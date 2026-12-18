import TimeTravelZF.BoundaryTableNestedInsertProof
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

open Support.Check.Origin (leftHole rightHole)

def outputAt (k : Nat) (policy : Program 3) (g i p b table log pc w c j l : Term n) :=
  let N := (header g).budget
  let src := Batch.Mixed.now k policy g i
  let first := Batch.Mixed.now k policy g (.unary .succ i)
  let second := Batch.Mixed.now k policy g (Ordinary.bump 2 i)
  let dst := Batch.Mixed.now k policy g (Ordinary.bump 4 i)
  let v := Batch.Mixed.callerPage k N p b
  let q := Batch.Mixed.callerFields k N p b
  let z := width k src.board
  let h := size src.log
  let u := triggerFrame 3 w z c h
  let d := triggerFrame 4 w z c h
  let mid := nextLog k N log (leftHole c) first.log (debit first.board) pc u
  let out := finalLog k policy g i log pc w c src
  let y := commonFrame k v w z
  let value := evidencePair (valAt k N v pc u first) (valAt k N v pc d second)
  let cert₁ := retarget k N v q log (leftHole c) pc u y first
  let cert₂ := retarget k N v q mid (rightHole c) pc d y second
  let tree := TreeScan.node (Cert.header (inner c) value y .zero) cert₁ cert₂
  let parent := Nested.Right.moved k v w
  let arg := Merge.image k v z
  verified k N table dst.log dst.board out parent (.unary TriggerKeys.insertKey (pair j (pair l c)))
    (proofValue arg value) (proofCode parent arg j l c value tree)

def execute (pc : Term n)
    (pre : Proof Δ (Active.entry k init rest decide scanner a i x p b table log labels w c y shelf j l))
    (num : Proof Δ (.eq (Env.nums w) .zero))
    (ends : Proof Δ (endpoints k (Batch.Mixed.now k (Block.policyAt k init rest decide)
      (SourceBudget.input k a) i) x w j l)) :
    Proof Δ (.conj (Active.result k init rest decide scanner a i x p b table log pc labels w c y shelf)
      (outputAt k (Block.policyAt k init rest decide) (SourceBudget.input k a) i p b table log pc w c j l)) := by
  have done := runBlock pc pre
  have arrows := fromEntry pre done ends
  have joined := unite done num
  exact .conjIntro done (pack (.conjLeft joined) (.conjLeft arrows) (.conjRight arrows) (.conjRight joined))

def statement (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x p b table log pc labels w c y shelf j l : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  Formula.imp (Active.entry k init rest decide scanner a i x p b table log labels w c y shelf j l)
    (.imp (.eq (Env.nums w) .zero)
    (.imp (endpoints k (Batch.Mixed.now k pol g i) x w j l)
    (.conj (Active.result k init rest decide scanner a i x p b table log pc labels w c y shelf)
      (outputAt k pol g i p b table log pc w c j l))))

def executeInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (
      statement k init rest decide scanner (.var 14) (.var 13) (.var 12) (.var 11) (.var 10)
        (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (.impIntro (execute _ (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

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
