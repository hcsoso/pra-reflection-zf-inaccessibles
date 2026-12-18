import TimeTravelZF.BoundaryTableArchiveReturn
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

namespace PhysicalBook
open Saved
open Saved.Dependencies (datum context fields terms unpair)
open Travel (size)
variable {book row : Term n} {src₀ dst₀ : Row n}

def onPage (k : Nat) (N p v table log f x t r w m u l A B c C D : Term n) :=
  Formula.conj (ByTable.holds N table (snapshot k p v) log f x t r w m)
    (.conj (ChoiceBatch.linked k N p v (keyDot t) (markDot t) u (Annotation.origin t) l A B c C D)
      (.eq (Command.pointer u) .zero))

def extendTicket (y : Term n) (old : Proof Δ (ByTable.holds N table s log f x t r w m)) :
    Proof Δ (ByTable.holds N table s (Travel.snoc log y) f x t r w m) :=
  .conjIntro (.conjLeft old) (.conjIntro (Mixed.laterHit y (.conjLeft (.conjRight old)))
    (.conjRight (.conjRight old)))

def appendPage (b : Term n) (old : Proof Δ (onPage k N p v table log f x t r w m u l A B c C D)) :
    Proof Δ (onPage k N (savedPage p b) v table log f x t r w m u l A B c C D) :=
  .conjIntro (TableCopy.preserve (appendLink _ _ _ _ _) (unchanged _ _ _ _) (.conjLeft old))
    (.conjIntro ((ChoiceBatch.unpack (.conjLeft (.conjRight old))).appendPage b).give
      (.conjRight (.conjRight old)))

def appendLog (y : Term n) (old : Proof Δ (onPage k N p v table log f x t r w m u l A B c C D)) :
    Proof Δ (onPage k N p v table (Travel.snoc log y) f x t r w m u l A B c C D) :=
  .conjIntro (extendTicket y (.conjLeft old)) (.conjRight old)

def changeBoard (pages : Proof Δ (.eq P p)) (board : Proof Δ (.eq V v))
    (old : Proof Δ (onPage k N p v table log f x t r w m u l A B c C D)) :
    Proof Δ (onPage k N P V table log f x t r w m u l A B c C D) :=
  .conjIntro (TableCopy.change (Paste.viewEq k pages board) (.conjLeft old))
    (.conjIntro ((ChoiceBatch.unpack (.conjLeft (.conjRight old))).change pages board).give
      (.conjRight (.conjRight old)))

def anchored (k : Nat) (N p table log j f x t r w m u l A B c C D : Term n) :=
  Formula.conj (.conj (Inputs.inRange log j) (Inputs.inRange p (index (Env.get log j))))
    (.conj (Internal.lower j (.unary .succ (Links.number r)))
      (onPage k N p (Saved.board p log j) table log f x t r w m u l A B c C D))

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

end PhysicalBook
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
