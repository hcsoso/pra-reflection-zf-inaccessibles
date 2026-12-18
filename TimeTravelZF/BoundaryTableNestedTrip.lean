import TimeTravelZF.BoundaryTableNestedInduction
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
variable {dst : Term n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Right
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
variable {ar : Term n}

open Lowering
open ProofTree.Move (form proofAt)
open ProofTree.Context (owner)
open Cert (header pointer details)
open ProofTree.Path (pick gap useLeft useRight)

open Denials (rank)
open Path.Copy (L R)
variable {src₀ dst₀ : Row n} {Y Z : Term n}

def cross (pages : Proof Δ (.eq dst₀.log src₀.log))
    (board : Proof Δ (.eq dst₀.board (Merge.output k v src₀.board (Travel.fields a d pivot h z))))
    (old : Proof Δ (archived k N table src₀.log src₀.board log bound y f x c))
    (paid : Proof Δ (Internal.lower (Merge.cap (Travel.fields a d pivot h z)) (required f))) :
    Proof Δ (ready k N table dst₀.log dst₀.board log bound v y f
      (Right.run k v (Travel.fields a d pivot h z) c)) :=
  Nested.change pages board (copyTreeInPRA v a d pivot h z old paid)

def onReturn (step : Proof Δ (Regularity.afterTrip k driver g i X Y Z J a d v pivot H))
    (old : Proof Δ (archived k N table (here k driver g i).log (here k driver g i).board
      log bound y f x c))
    (paid : Proof Δ (Internal.lower (Merge.cap (Travel.fields a d pivot J Y)) (required f))) :
    let dst := here k driver g (.unary .succ i)
    Proof Δ (ready k N table dst.log dst.board log bound v y f
      (Right.run k v (Travel.fields a d pivot J Y) c)) := by
  have data := Proof.conjRight (Proof.conjRight step)
  exact cross (.conjLeft data) (.conjRight (.conjRight (.conjRight data))) old paid

def repeatDraw (a : Term n) (len : Nat)
    (old : Proof Δ (archived k N table p b log bound y f x c)) :
    Proof Δ (archived k N table (Series.logAt k N p b a len) (Series.body k N p b a len)
      log bound y f x c) := by
  induction len with
  | zero => exact old
  | succ j ih =>
    exact Nested.draw (Series.flag j) a .one
      (.binary (Machine.upperEdges k) (Series.body k N p b a j) a) ih

def onPair (step : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (old : Proof Δ (archived k (header g).budget table (Batch.Mixed.now k policy g i).log
      (Batch.Mixed.now k policy g i).board log bound y f x c)) :
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (archived k (header g).budget table dst.log dst.board log bound y f x c) := by
  have data := Proof.conjRight (Proof.conjRight step)
  exact Nested.change (.conjLeft data) (.conjLeft (.conjRight data))
    (repeatDraw .zero 2 (Nested.pay old))

def onInsert (step : Proof Δ (matchesRow dst₀ (History.Insertion.issue k cfg src₀ a)))
    (old : Proof Δ (archived k cfg.budget table src₀.log src₀.board log bound y f x c)) :
    Proof Δ (archived k cfg.budget table dst₀.log dst₀.board log bound y f x c) := by
  let v := debit src₀.board
  let j := level k v a
  let p := src₀.log
  let N := cfg.budget
  let u := History.Insertion.base k N p v a
  let w := History.Insertion.firstRoof k N p v a j
  have init := Nested.draw .zero j .zero (.binary (Machine.insertEdges k) v a) (Nested.pay old)
  have first := Nested.draw .one j .one (.binary (Machine.upperEdges k) u j) init
  have second := Nested.draw .one j .one (.binary (Machine.upperEdges k) w j) first
  exact Nested.change (.conjLeft step) (.conjLeft (.conjRight step)) second

def onMixed (step : Proof Δ (Batch.Mixed.returned k policy g i p b))
    (old : Proof Δ (archived k (header g).budget table (Batch.Mixed.now k policy g i).log
      (Batch.Mixed.now k policy g i).board log bound y f x c))
    (paid : Proof Δ (Internal.lower (header g).budget (.unary .succ (required f)))) :
    let N := (header g).budget
    let v := Batch.Mixed.callerPage k N p b
    let q := Batch.Mixed.callerFields k N p b
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (ready k N table dst.log dst.board log bound v y f (Right.run k v q c)) := by
  have data := Proof.conjRight (Proof.conjRight step)
  have cap := replaceBound (Batch.Mixed.fullCap k (header g).budget p b).symmEq (.refl _)
    (prevAllowance paid)
  exact cross (src₀ := Batch.Mixed.now k policy g i) (.conjLeft data) (.conjLeft (.conjRight data)) old cap

end Right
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
