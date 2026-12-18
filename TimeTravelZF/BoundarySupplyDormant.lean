import TimeTravelZF.BoundarySupplyThaw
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


def sameDots (k : Nat) (p P v : Term n) :
    Proof Δ (.eq (Travel.dots (snapshot k P v)) (Travel.dots (snapshot k p v))) :=
  (Prefix.Check.dotsEq _ _ _).eqTrans (Prefix.Check.dotsEq _ _ _).symmEq

def sameGraph (k : Nat) (p P v : Term n) :
    Proof Δ (.eq (Travel.graph (snapshot k P v)) (Travel.graph (snapshot k p v))) :=
  mapOne .leftCode ((Prefix.Check.graphEq _ _ _).eqTrans (Prefix.Check.graphEq _ _ _).symmEq)

def unchanged (k : Nat) (p P v : Term n) :
    Directed (snapshot k p v) (snapshot k P v) where
  edge := fun h => Travel.Agreement.transferSame (sameDots _ _ _ _) (sameGraph _ _ _ _) h

def appendLink (k : Nat) (N p v b : Term n) :
    Inputs.Archive.Link N (snapshot k p v) (snapshot k (savedPage p b) v) := by
  intro Γ y z i a d past point formula h
  have ds := sameDots (Δ := Γ) k p (savedPage p b) v
  have gs := sameGraph (Δ := Γ) k p (savedPage p b) v
  have slot (x a : Term n) (hit : Proof Γ (Travel.slot (Travel.dots (snapshot k p v)) x a)) :
      Proof Γ (Travel.slot (Travel.dots (snapshot k (savedPage p b) v)) x a) :=
    (mapTwo Lists.lookup ds (.refl _)).eqTrans hit
  have page (j t : Term n) (hit : Proof Γ (Travel.slot (fst (snapshot k p v)) j t)) :
      Proof Γ (Travel.slot (fst (snapshot k (savedPage p b) v)) j t) := by
    have lt := replaceBound (Supply.pageSize k p v) (.refl _) (Grid.inside hit)
    have read := Inputs.available (g := p) (i := j) lt
    have eq := (Inputs.value (pageSlot k v read)).symmEq.eqTrans (Inputs.value hit)
    exact (pageSlot k v (Travel.Birth.old (cell b .zero) read)).eqTrans (mapOne .succ eq)
  exact .conjIntro (Denials.rebase (.conjLeft h) (slot _ _) (slot _ _) (page _ _))
    (changeMem gs (.conjRight h))

def appendPage (b : Term n) (old : Proof Δ (onPage k N p v table log f x t r w m u l A B c C D)) :
    Proof Δ (onPage k N (savedPage p b) v table log f x t r w m u l A B c C D) :=
  .conjIntro (preserve (appendLink _ _ _ _ _) (unchanged _ _ _ _) (.conjLeft old))
    (.conjIntro ((ChoiceBatch.unpack (.conjLeft (.conjRight old))).appendPage b).give
      (.conjRight (.conjRight old)))

def appendLog (y : Term n) (old : Proof Δ (onPage k N p v table log f x t r w m u l A B c C D)) :
    Proof Δ (onPage k N p v table (Travel.snoc log y) f x t r w m u l A B c C D) :=
  .conjIntro (extendLog y (.conjLeft old)) (.conjRight old)

def changeBoard (pages : Proof Δ (.eq P p)) (board : Proof Δ (.eq V v))
    (old : Proof Δ (onPage k N p v table log f x t r w m u l A B c C D)) :
    Proof Δ (onPage k N P V table log f x t r w m u l A B c C D) :=
  .conjIntro (change (Paste.viewEq k pages board) (.conjLeft old))
    (.conjIntro ((ChoiceBatch.unpack (.conjLeft (.conjRight old))).change pages board).give
      (.conjRight (.conjRight old)))

/-- Save the old call on the intermediate page, after the key and
before the marker. The archive already contains both new entries. -/
def freezePair (old : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D))
    (step : Proof Δ (ChoiceBatch.switched k driver g i a)) :
    Proof Δ (onPage k (header g).budget (here k driver g (.unary .succ i)).log
      (ChoiceBatch.savedAt k driver g i a) table log f x t r w m u l A B c C D) := by
  let now := here k driver g i
  let N := (header g).budget
  let b := debit now.board
  let page := Series.body k N now.log b a 1
  have link := ChoiceBatch.unpack (Proof.conjLeft (.conjRight old))
  have saved : Proof Δ (onPage k N (Series.logAt k N now.log b a 1) page
      table log f x t r w m u l A B c C D) :=
    .conjIntro (series a 1 (pay (.conjLeft old)))
      (.conjIntro (link.pay.series a 1).give (.conjRight (.conjRight old)))
  have next := Proof.conjRight (.conjRight (.conjRight step))
  exact changeBoard (.conjLeft next) (.refl _) (appendPage page saved)

def freezeCut (old : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D))
    (now : Proof Δ (current k (compile k driver) g i))
    (tick : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (ok : Proof Δ (Ordinary.entry (here k driver g i).board h))
    (step : Proof Δ (ChoiceBatch.switched k driver g (.unary .succ i) .zero))
    (pc F o W deps ctx ann kids : Term n) :
    let dst := here k driver g (.unary .succ (.unary .succ i))
    Proof Δ (onPage k (header g).budget dst.log (ChoiceBatch.savedAt k driver g (.unary .succ i) .zero)
      table (extendedLog k driver g i pc F o log W deps ctx ann kids) f x t r w m u l A B c C D) :=
  appendLog _ (freezePair (retain old now tick ok) step)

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
