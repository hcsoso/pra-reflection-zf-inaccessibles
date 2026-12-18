import TimeTravelZF.BoundaryTableNestedPages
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

variable {src₀ dst₀ : Row n} {Y Z : Term n}

def change (pages : Proof Δ (.eq P p)) (board : Proof Δ (.eq V v))
    (old : Proof Δ (archived k N table p v log bound y f x c)) :
    Proof Δ (archived k N table P V log bound y f x c) := by
  have arg := mapTwo .pairCode (.refl table) (mapTwo .pairCode pages board)
  have cfg := mapTwo .pairCode (.refl N) (mapTwo .pairCode arg
    (mapTwo .pairCode (Paste.viewEq k pages board) (.refl (pair log bound))))
  exact .conjIntro (.conjLeft old)
    ((mapTwo (paramCourse (Parametric.step (test k))) (.refl c) cfg).eqTrans (.conjRight old))

def afterTrip (step : Proof Δ (Regularity.afterTrip k driver g i X Y Z J a d v pivot H))
    (old : Proof Δ (archived k N table (here k driver g i).log v log bound y f x c)) :
    let dst := here k driver g (.unary .succ i)
    Proof Δ (archived k N table dst.log dst.board log bound y f x c) := by
  have data := Proof.conjRight (Proof.conjRight step)
  have out := Proof.conjRight (Proof.conjRight (Proof.conjRight data))
  exact change (.conjLeft data) out (restore _ _ _ _ _ _ old)

def triple (step : Proof Δ (matchesRow dst₀ (History.Insertion.issue k cfg src₀ a)))
    (old : Proof Δ (archived k N table src₀.log v log bound y f x c)) :
    Proof Δ (archived k N table dst₀.log v log bound y f x c) :=
  change (.conjLeft step) (.refl _) (appendPage _ (appendPage _ (appendPage _ old)))

def duringPair (step : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (old : Proof Δ (archived k N table (Batch.Mixed.now k policy g i).log v log bound y f x c)) :
    Proof Δ (archived k N table (Batch.Mixed.now k policy g (.unary .succ i)).log v log bound y f x c) :=
  change (.conjLeft (.conjRight (.conjRight step))) (.refl _) (appendPage _ (appendPage _ old))

def mixedReturn (step : Proof Δ (Batch.Mixed.returned k policy g i p b))
    (old : Proof Δ (archived k N table (Batch.Mixed.now k policy g i).log
      (Batch.Mixed.callerPage k (header g).budget p b) log bound y f x c)) :
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (archived k N table dst.log dst.board log bound y f x c) := by
  have data := Proof.conjRight (Proof.conjRight step)
  exact change (.conjLeft data) (.conjLeft (.conjRight data)) (restore _ _ _ _ _ _ old)

def across (pc w d : Term n)
    (step : Proof Δ (matchesRow (Batch.Mixed.now k policy g (.unary .succ i))
      (History.Insertion.issue k (header g) src₀ a)))
    (post : Proof Δ (Batch.Mixed.post k policy g i p b))
    (old : Proof Δ (archived k (header g).budget table src₀.log
      (Batch.Mixed.callerPage k (header g).budget p b) log bound y f x c)) :
    let dst := Batch.Mixed.now k policy g (Ordinary.bump 4 i)
    Proof Δ (archived k (header g).budget table dst.log dst.board
      (finalLog k policy g i log pc w d src₀) bound y f x c) := by
  have first := duringPair (Proof.conjLeft post) (triple step old)
  have second := duringPair (Proof.conjLeft (Proof.conjRight post)) first
  have back := mixedReturn (Proof.conjRight (Proof.conjRight post)) second
  exact appendLog _ (appendLog _ back)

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
