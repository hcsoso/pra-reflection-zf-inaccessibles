import TimeTravelZF.BoundarySupplyDormant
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


def nextTime (k : Nat) (N p b i : Term n) (a : Nat) :
    Proof Δ (.eq (time k N p b i (a+1)) (.unary .succ (time k N p b i a))) :=
  Target.appendSize (Series.logAt k N p b i a) (Series.body k N p b i a)

/-- The fixed part of a log entry carries the saved pivot. The key
and marker were drawn consecutively, even if both have since moved. -/
def index (row : Term n) :=
  Term.unary .succ (Travel.stamp (fst (snd (fst (snd (snd row))))))

def board (p log j : Term n) := Env.get p (index (Env.get log j))

def indexEq (hit : Proof Δ (pointsTo log (size log) f t r)) :
    Proof Δ (.eq (index (Env.get log (Links.number r))) (.unary .succ (Travel.stamp (Annotation.pivot t)))) := by
  have eq := Inputs.value (Proof.conjLeft (.conjRight hit))
  have site := leftField (rightField (rightField eq))
  have pivot := leftField (rightField site)
  exact mapOne .succ (mapOne .leftCode (mapOne .rightCode pivot))

def pivotAtTime (old : Proof Δ (onPage k N p b table log f x t r w m u l A B c C D)) :
    Proof Δ (.eq (Travel.stamp (Annotation.pivot t)) A) := by
  have link := ChoiceBatch.unpack (Proof.conjLeft (.conjRight old))
  have val := Proof.conjRight (Proof.conjLeft (Proof.conjLeft old))
  have live := Denials.unpack (Proof.conjLeft (Proof.conjRight val))
  have mark := Copy.markEq link (Proof.conjRight val)
  have stamp := leftField (rightField mark)
  have page := (Inputs.value live.page).symmEq.eqTrans (Inputs.value
    ((mapTwo Lists.lookup (.refl _) stamp).eqTrans (pageSlot k _ link.past)))
  have ds := (mapOne .leftCode page).eqTrans (pairFields.left _ _)
  have pivot := (Inputs.value live.origin).symmEq.eqTrans (Inputs.value (readRoof ds link.pivot))
  exact leftField (rightField pivot)

def locate (old : Proof Δ (onPage k N p b table log f x t r w m u l A B c C D))
    (clock : Proof Δ (.eq B (.unary .succ A))) :
    Proof Δ (.eq (board p log (Links.number r)) u) := by
  have hit := Proof.conjLeft (.conjRight (.conjLeft old))
  have link := ChoiceBatch.unpack (Proof.conjLeft (.conjRight old))
  have slot := (indexEq hit).eqTrans ((mapOne .succ (pivotAtTime old)).eqTrans clock.symmEq)
  exact (mapTwo getDefault (.refl _) slot).eqTrans (Inputs.value link.past)

def anchored (k : Nat) (N p table log j f x t r w m u l A B c C D : Term n) :=
  Formula.conj (.conj (Inputs.inRange log j) (Inputs.inRange p (index (Env.get log j))))
    (.conj (Internal.lower j (.unary .succ (Links.number r)))
      (onPage k N p (board p log j) table log f x t r w m u l A B c C D))

def earlier (old : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D)) :
    Proof Δ (Internal.lower (size log) (.unary .succ (Links.number r))) :=
  .conjLeft (.conjLeft (.conjRight (.conjLeft old)))

def recover {T : Term n}
    (outer : Proof Δ (armed k driver g i table log F X T R W M v L I J E P Q))
    (clock : Proof Δ (.eq J (.unary .succ I)))
    (old : Proof Δ (anchored k (header g).budget (here k driver g i).log table log
      (Links.number R) f x t r w m u l A B c C D))
    (done : Proof Δ (delivered k driver g i table F T W M v L I J E P Q)) :
    Proof Δ (armed k driver g (.unary .succ i) table log f x t r w m u l A B c C D) := by
  have addr := locate outer clock
  have restored := changeBoard (.refl _) addr.symmEq (Proof.conjRight (.conjRight old))
  exact restore restored (.conjLeft (.conjLeft (.conjRight (.conjLeft done))))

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
