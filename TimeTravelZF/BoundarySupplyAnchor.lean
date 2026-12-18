import TimeTravelZF.BoundarySupplyClock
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

namespace Saved
open Track.Batch (Directed)
open Prefix.Check (project)
variable {Y Z : Term n}


def indexCongr (eq : Proof Δ (.eq a b)) : Proof Δ (.eq (index a) (index b)) :=
  mapOne .succ (mapOne .leftCode (mapOne .rightCode (mapOne .leftCode
    (mapOne .rightCode (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode eq)))))))

def growArchive (b : Term n)
    (old : Proof Δ (anchored k N p table log j f x t r w m u l A B c C D)) :
    Proof Δ (anchored k N (savedPage p b) table log j f x t r w m u l A B c C D) := by
  have range := Proof.conjLeft old
  have hit := Travel.Birth.old (cell b .zero) (Inputs.available (Proof.conjRight range))
  have next := appendPage b (Proof.conjRight (.conjRight old))
  exact .conjIntro (.conjIntro (.conjLeft range) (Grid.inside hit))
    (.conjIntro (.conjLeft (.conjRight old)) (changeBoard (.refl _) (Inputs.value hit) next))

def growLog (y : Term n)
    (old : Proof Δ (anchored k N p table log j f x t r w m u l A B c C D)) :
    Proof Δ (anchored k N p table (Travel.snoc log y) j f x t r w m u l A B c C D) := by
  have range := Proof.conjLeft old
  have hit := Travel.Birth.keep y (Inputs.available (Proof.conjLeft range))
  have eq := indexCongr (Inputs.value hit)
  have lt := replaceBound (.refl _) (mapOne .succ eq.symmEq) (Proof.conjRight range)
  have next := appendLog y (Proof.conjRight (.conjRight old))
  exact .conjIntro (.conjIntro (Grid.inside hit) lt) (.conjIntro (.conjLeft (.conjRight old))
    (changeBoard (.refl _) (mapTwo getDefault (.refl _) eq) next))

def relocate (eq : Proof Δ (.eq P p))
    (old : Proof Δ (anchored k N p table log j f x t r w m u l A B c C D)) :
    Proof Δ (anchored k N P table log j f x t r w m u l A B c C D) := by
  have range := Proof.conjLeft old
  have lt := replaceBound (mapOne Lists.size eq.symmEq) (.refl _) (Proof.conjRight range)
  exact .conjIntro (.conjIntro (.conjLeft range) lt) (.conjIntro (.conjLeft (.conjRight old))
    (changeBoard eq (mapTwo getDefault eq (.refl _)) (.conjRight (.conjRight old))))

def install {T : Term n}
    (parent : Proof Δ (onPage k N p b table log F X T R W M v L I J E P Q))
    (clock : Proof Δ (.eq J (.unary .succ I)))
    (order : Proof Δ (Internal.lower (Links.number R) (.unary .succ (Links.number r))))
    (child : Proof Δ (onPage k N p v table log f x t r w m u l A B c C D)) :
    Proof Δ (anchored k N p table log (Links.number R) f x t r w m u l A B c C D) := by
  have hit := Proof.conjLeft (.conjRight (.conjLeft parent))
  have link := ChoiceBatch.unpack (Proof.conjLeft (.conjRight parent))
  have eq := (indexEq hit).eqTrans ((mapOne .succ (pivotAtTime parent)).eqTrans clock.symmEq)
  have page := (mapTwo Lists.lookup (.refl _) eq).eqTrans link.past
  exact .conjIntro (.conjIntro (.conjLeft hit) (Grid.inside page))
    (.conjIntro order (changeBoard (.refl _) (Inputs.value page) child))

def capture (old : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D))
    (now : Proof Δ (current k (compile k driver) g i))
    (tick : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (ok : Proof Δ (Ordinary.entry (here k driver g i).board h))
    (step : Proof Δ (ChoiceBatch.switched k driver g (.unary .succ i) .zero))
    (parent : Proof Δ (newCall k driver g i table pc F o log W deps ctx ann kids)) :
    let dst := here k driver g (.unary .succ (.unary .succ i))
    let next := extendedLog k driver g i pc F o log W deps ctx ann kids
    Proof Δ (anchored k (header g).budget dst.log table next
      (Links.number (reference log F ctx ann kids)) f x t r w m u l A B c C D) := by
  have child := freezeCut old now tick ok step pc F o W deps ctx ann kids
  have idx : Proof Δ (.eq (Links.number (reference log F ctx ann kids)) (size log)) :=
    pairFields.left _ _
  exact install parent (nextTime _ _ _ _ _ 0) (replaceBound idx.symmEq (.refl _) (earlier old)) child

end Saved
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
