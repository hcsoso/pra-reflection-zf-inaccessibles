import TimeTravelZF.BoundarySupplyDouble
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

def projectLeft (v q : Term n) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (.eq (project k x (Merge.output k b v q)) (project k x b)) := by
  refine casesOf (P := Internal.lower x (.numeral k)) (Q := upper x (.numeral k))
    (Internal.compare x (.numeral k)) ?_ ?_
  · have le : Proof (Internal.lower x (.numeral k) :: Δ) (Internal.lower x (.numeral k)) := assumeEq
    have hit := actualSlot (PRA.under _ hx) le
    exact (Projection.hasDot (leftOrdinary v q hit)).eqTrans (Projection.hasDot hit).symmEq
  · have lt : Proof (upper x (.numeral k) :: Δ) (slotBound k x) := PairRange.strictBound assumeEq
    exact (Projection.noDot (ordinaryNone _ lt)).eqTrans (Projection.noDot (ordinaryNone b lt)).symmEq

def dotSlot (v q : Term n) (h : Proof Δ (Travel.slot (Travel.dots (snapshot k p b)) x a)) :
    Proof Δ (Travel.slot (Travel.dots (snapshot k p (Merge.output k b v q))) x a) := by
  have ds := Prefix.Check.dotsEq (Δ := Δ) (archive k p) k b
  have hx := replaceBound (Projection.countOf ds) (.refl _) (Grid.inside h)
  have hy := Reserve.stayed v q hx
  have dt := Prefix.Check.dotsEq (Δ := Δ) (archive k p) k
    (Merge.output k b v q)
  have eq := (Projection.pointOf dt hy).eqTrans ((projectLeft v q hx).eqTrans
    ((Projection.pointOf ds hx).symmEq.eqTrans (Inputs.value h)))
  have lt := replaceBound (Projection.countOf dt).symmEq (.refl _) hy
  exact (Inputs.available lt).eqTrans (mapOne .succ eq)


def directed (k : Nat) (p v b a d pivot j z : Term n) :
    Directed (snapshot k p v) (snapshot k p (Merge.output k v b (Travel.fields a d pivot j z))) where
  edge := by
    intro Γ x y h
    let q := Travel.fields a d pivot j z
    let ar := archive k p
    have len := Prefix.Check.countEq (Δ := Γ) ar k v
    have left := leftBound b q (replaceBound len (.refl _) (Proof.conjLeft h))
    have right := leftBound b q (replaceBound len (.refl _) (Proof.conjLeft (.conjRight h)))
    have old := changeMem (mapOne .leftCode (Prefix.Check.graphEq ar k v)).symmEq
      (Proof.conjRight (.conjRight h))
    have hit := Merge.glueStep left right (Merge.leftLink k b a d pivot j z old)
    have out := (Paste.sizeEq (Δ := Γ) k ar v b q).symmEq
    exact .conjIntro (replaceBound out (.refl _) left) (.conjIntro (replaceBound out (.refl _) right)
      (changeMem (mapOne .leftCode (Paste.diagramEq k ar v b q)) (changeMem (satEq _ _ _) hit)))

def restoreLink (k : Nat) (N p v b a d pivot j z : Term n) :
    Inputs.Archive.Link N (snapshot k p v)
      (snapshot k p (Merge.output k v b (Travel.fields a d pivot j z))) := by
  intro Γ y t i r s past point formula h
  let q := Travel.fields a d pivot j z
  have old := Proof.conjLeft h
  have hy := Grid.inside (Proof.conjLeft old)
  have refl := (directed k p v b a d pivot j z).edge (i := y) (j := y)
    (Γ := Γ) (.conjIntro hy (.conjIntro hy (.conjRight h)))
  have same : Proof Γ (.eq (fst (snapshot k p (Merge.output k v b q))) (fst (snapshot k p v))) :=
    (pairFields.left _ _).eqTrans (pairFields.left _ _).symmEq
  exact .conjIntro (Denials.rebase old (dotSlot b q) (dotSlot b q)
    (fun hit => (mapTwo Lists.lookup same (.refl _)).eqTrans hit)) (.conjRight (.conjRight refl))

/-- The board is fixed. The archive and the proof log can grow. -/
def onPage (k : Nat) (N p v table log f x t r w m u l A B c C D : Term n) :=
  Formula.conj (holds N table (snapshot k p v) log f x t r w m)
    (.conj (ChoiceBatch.linked k N p v (keyDot t) (markDot t) u (Annotation.origin t) l A B c C D)
      (.eq (Command.pointer u) .zero))

def restore (old : Proof Δ (onPage k (header g).budget (here k driver g i).log v
      table log f x t r w m u l A B c C D))
    (step : Proof Δ (Regularity.afterTrip k driver g i X Y Z J a d v pivot H)) :
    Proof Δ (armed k driver g (.unary .succ i) table log f x t r w m u l A B c C D) := by
  let b := (here k driver g i).board
  have data := Proof.conjRight (.conjRight step)
  have out := Proof.conjRight (.conjRight (.conjRight data))
  have next := preserve (restoreLink k _ _ v b a d pivot J Y)
    (directed k _ v b a d pivot J Y) (Proof.conjLeft old)
  exact .conjIntro (change (Paste.viewEq k (.conjLeft data) out) next)
    (.conjIntro (ChoiceBatch.keepLeft (.conjLeft (.conjRight old)) step) (.conjRight (.conjRight old)))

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
