import TimeTravelZF.BoundaryTableNestedActiveRun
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

open Support.Check.Origin (leftHole rightHole)

def imageList (k : Nat) (v w z h c : Term n) (j : Nat) :
    Proof Δ (.eq (translated k v (Env.obj (triggerFrame j w z c h)))
      (TreeScan.push (Merge.image k v z) (translated k v (Env.obj w)))) :=
  (mapTwo (Machine.Trip.slots k) (.conjLeft (Env.saveEq w z (pair (tagTerm j c) h))) (.refl _)).eqTrans
    (mappedCons (Machine.Trip.shift k) z (Env.obj w) (Merge.count v))

def commonFrame (k : Nat) (v w z : Term n) :=
  Env.extended false (Nested.Right.moved k v w) (Merge.image k v z)

def same (k : Nat) (v z h c : Term n) (j : Nat) (num : Proof Δ (.eq (Env.nums w) .zero)) :
    Proof Δ (equalEnv (commonFrame k v w z) (Nested.Right.moved k v (triggerFrame j w z c h))) := by
  have moved₀ := Nested.Right.projections (Δ := Δ) k v w
  have moved₁ := Nested.Right.projections (Δ := Δ) k v (triggerFrame j w z c h)
  have e := Env.extendEq (Δ := Δ) false (Nested.Right.moved k v w) (Merge.image k v z)
  have obj := (Proof.conjLeft moved₁).eqTrans (imageList _ _ _ _ _ _ _)
  have nums := (Proof.conjRight moved₁).eqTrans (.conjRight (Env.saveEq _ _ _))
  exact .conjIntro ((Proof.conjLeft e).eqTrans
    ((mapTwo .nodeCode (.refl _) (.conjLeft moved₀)).eqTrans obj.symmEq))
    ((Proof.conjRight e).eqTrans ((Proof.conjRight moved₀).eqTrans (num.eqTrans nums.symmEq)))

def self (j : Nat)
    (ok : Proof Δ (ByTable.holds N table s log f x t r (triggerFrame j w z c h)
      (translated k v (Env.obj (triggerFrame j w z c h))))) :
    Proof Δ (Travel.Agreement.agrees s (Merge.image k v z) (Merge.image k v z)) := by
  have live := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight ok)))
  have hit := Color.Boards.first (imageList (Δ := Δ) k v w z h c j)
  have e := Inputs.value hit
  exact Occurrence.transport e e (ObjectWalk.Mixed.reflexive live (Grid.inside hit))

def valAt (k : Nat) (N v pc w : Term n) (src : Row n) :=
  Copy.payload k v (specialNote k N src.log (debit src.board) pc w)

def certAt (k : Nat) (N v q log f pc w : Term n) (src : Row n) :=
  let p := src.log
  let b := debit src.board
  let x := Series.handle k N p b .zero 0
  let z := Series.handle k N p b .zero 1
  let t := specialNote k N p b pc w
  let r := specialRef log f
  cert k v q t r w f (Series.body k N p b .zero 1) .zero
    (time k N p b .zero 0) (time k N p b .zero 1) N (indices x) (indices z)

def retarget (k : Nat) (N v q log f pc w y : Term n) (src : Row n) :=
  Path.Retain.rebuild .zero y (Exit.neg f) (valAt k N v pc w src)
    (certAt k N v q log f pc w src) .zero (Nested.Right.moved k v w) (Exit.neg f)

def atReceiver (eq : Proof Δ (equalEnv y (Nested.Right.moved k v w)))
    (old : Proof Δ (treeAt k N dst v q table L log f pc w src)) :
    Proof Δ (archived k N table dst.log dst.board L (size L) y (Exit.neg f)
      (valAt k N v pc w src) (retarget k N v q log f pc w y src)) :=
  Path.Retain.PhysicalReturn.reframe eq old

def inner (c : Term n) := targetJoin (Exit.neg (leftHole c)) (Exit.neg (rightHole c))

def joined (k : Nat) (policy : Program 3) (g i p b table log pc w c : Term n) :=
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
  Formula.conj (Travel.Agreement.agrees (snapshot k dst.log dst.board) (Merge.image k v z) (Merge.image k v z))
    (archived k N table dst.log dst.board out (size out) y (inner c) value
      (TreeScan.node (Cert.header (inner c) value y .zero) cert₁ cert₂))

def unite (e : Proof Δ (result k init rest decide scanner a i x p b table log pc labels w c y shelf))
    (num : Proof Δ (.eq (Env.nums w) .zero)) :
    Proof Δ (joined k (Block.policyAt k init rest decide) (SourceBudget.input k a) i p b table log pc w c) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let v := Batch.Mixed.callerPage k (header g).budget p b
  let z := width k src.board
  let h := size src.log
  have l := atReceiver (same k v z h c 3 num) (Proof.conjLeft (Proof.conjLeft e))
  have r := atReceiver (same k v z h c 4 num) (Proof.conjRight (Proof.conjLeft e))
  have done := Proof.conjLeft (Proof.conjRight e)
  have both := Proof.conjRight (Proof.conjLeft (Proof.conjLeft (Proof.conjRight done)))
  have live := self 3 (Proof.conjLeft (Proof.conjLeft both))
  exact .conjIntro live (Nested.combine .zero l r)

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
