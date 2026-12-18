import TimeTravelZF.BoundarySupplyRoute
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

namespace Paste
open Travel.Birth (boundedEdge)
open Ledger.Seal
open Prefix.Check (paged rowValue trace)
variable {ar : Term n}

namespace Route
open Travel.Agreement
open Cert.Vault.Correspondence (agreement)
open Travel.Agreement.ObjectWalk (pairElim)

def pointAt (receiver r : Term n) := Ledger.Facts.pt (resumed receiver) r
def liveAt (receiver r : Term n) := Env.get (imageList receiver) r

def reads (b C receiver w a r : Term n) (term : Aux.Num) (e : Term n) :=
  let I := pointAt receiver r
  let Y := liveAt receiver r
  Formula.conj (.eq (Truth.value w term) (rowLevel (resumed receiver) e))
    (.conj (Internal.lower (original receiver) (.unary .succ I))
    (.conj (Travel.slot C I Y)
    (.conj (Return.same b Y (Ledger.Facts.pt w a))
      (Return.same b (Ledger.Facts.pt w a) Y))))

def historyEq (link : Link Δ k N p b x z u j l A B c C D)
    (hit : Proof Δ (Travel.slot (Travel.dots (snapshot k p b)) x h)) :
    Proof Δ (.eq (Travel.history h) C) := by
  have key := (Inputs.value hit).symmEq.eqTrans
    ((Projection.pointOf (Prefix.Check.dotsEq (archive k p) k b) link.bound).eqTrans
      ((Projection.hasDot link.key).eqTrans (pairFields.right _ _)))
  exact rightField (rightField (rightField key))

def derive
    (reg₁ : Proof Δ (registered k N p b receiver u l A B c C D))
    (use : Proof Δ (Context.usable N q (snapshot k p b) log w
      (Delivery.denial a (val (num term))) x receiver))
    (shape : Proof Δ (.eq (source receiver) (Row.supply r e))) :
    Proof Δ (reads b C receiver w a r term e) := by
  have call := Context.call (g := Row.supply a (val (num term))) use
  have data := Track.read (Proof.conjLeft call)
  have payload := Proof.conjRight (Proof.conjRight (Proof.conjRight data.acc.value))
  have live := (Denials.unpack (Proof.conjLeft payload)).live
  have link := ChoiceBatch.unpack reg₁
  have hist := historyEq link live.key
  have frame := Context.branchEnv (Δ := Δ) (Annotation.counter (note receiver))
    (Annotation.frame (note receiver))
  have agreement₁ := Proof.conjRight (Proof.conjRight call)
  have numbers := compareNumbers shape (Proof.conjLeft agreement₁) (Proof.conjRight frame)
  have points := comparePoints (keySelf (archive k p) link)
    (changeSource shape (Proof.conjRight agreement₁))
  have old := selected data.rows (Proof.conjLeft points)
  have idx := mapTwo getDefault (Proof.conjLeft frame) (Proof.refl r)
  have slot₁ := (mapTwo Lists.lookup hist.symmEq idx).eqTrans old
  have len := (mapOne Lists.size hist.symmEq).eqTrans live.shape.length
  have pos := replaceBound len (.refl _) (Grid.inside slot₁)
  have both := Proof.conjRight (Proof.conjRight (Proof.conjRight points))
  have graph := mapOne .leftCode (Prefix.Check.graphEq (Δ := Δ) (archive k p) k b)
  exact .conjIntro numbers (.conjIntro pos (.conjIntro slot₁
    (.conjIntro (changeMem graph.symmEq (.conjLeft both))
      (changeMem graph.symmEq (.conjRight both)))))

def domain
    (reg₁ : Proof Δ (registered k N p b receiver u l A B c C D))
    (board : Proof Δ (Identity.coherent k b))
    (h₁ : Proof Δ (reads b C receiver w a r term e)) :
    Regularity.Domain Δ k u b (dot l .one A c C)
      (dot l .one A N (indices (original receiver))) (pointAt receiver r)
      (pointAt receiver r) (liveAt receiver r) := by
  have early := Proof.conjLeft (Proof.conjRight h₁)
  have pair₁ := Proof.conjRight (Proof.conjRight h₁)
  have pivot := boundOf (ChoiceBatch.unpack reg₁).pivot
  have saved := extendBound (extendBound pivot
    (fitOfGap ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _))))) early
  have right := Identity.read board (Proof.conjLeft (Proof.conjRight pair₁))
  exact ⟨saved,.conjLeft right,Reserve.entry l A N (Travel.Agreement.rangeSlot early),
    Reserve.entry l A c (.conjLeft pair₁)⟩

end Route
end Paste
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
