import TimeTravelZF.BoundarySupplyRead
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

/-- Preserve the frame fields and numerical bindings. Only object slots
are addresses on the copied board. -/
def frame (k : Nat) (u w : Term n) :=
  Env.packed (fst w) (fst (snd w)) (fst (snd (snd w)))
    (pair (Travel.mapped (Machine.Trip.shift k) (Env.obj w) (Merge.count u)) (Env.nums w))

def numbers (k : Nat) (u w : Term n) (term : Aux.Num) :
    Proof Δ (.eq (Truth.value w term) (Truth.value (frame k u w) term)) := by
  have fields := Env.unpack (Δ := Δ) (.refl (frame k u w))
  exact (Env.numberEq _ _).eqTrans ((mapTwo numberValue (.refl _) (Proof.conjRight fields).symmEq).eqTrans
    (Env.numberEq _ _).symmEq)

def binding (k : Nat) (u : Term n) (hit : Proof Δ (Travel.slot (Env.obj w) a x)) :
    Proof Δ (Travel.slot (Env.obj (frame k u w)) a (image k u x)) := by
  have fields := Env.unpack (Δ := Δ) (.refl (frame k u w))
  exact (mapTwo Lists.lookup (Proof.conjLeft fields) (.refl _)).eqTrans
    (mappedSlot (Machine.Trip.shift k) (Merge.count u) hit)

def point (k : Nat) (u : Term n) (hit : Proof Δ (Travel.slot (Env.obj w) a x)) :
    Proof Δ (.eq (image k u (Ledger.Facts.pt w a)) (Ledger.Facts.pt (frame k u w) a)) :=
  (mapTwo (Machine.Trip.shift k) (Inputs.value hit) (.refl _)).eqTrans
    (Inputs.value (binding k u hit)).symmEq

def token (k : Nat) (u z : Term n) :=
  Travel.Multi.row (image k u (Bank.base z)) (image k u (Bank.top z)) (image k u (Bank.owner z))

def ownerEq (k : Nat) (u z : Term n) :
    Proof Δ (.eq (Bank.owner (token k u z)) (image k u (Bank.owner z))) := by
  have a := (Ledger.tailEqOf (Δ := Δ) (.refl (token k u z))).eqTrans (Script.Scan.tailEq _ _)
  have b := (Ledger.tailEqOf a).eqTrans (Script.Scan.tailEq _ _)
  have c := (Ledger.tailEqOf b).eqTrans (Script.Scan.tailEq _ _)
  exact (Ledger.headEqOf c).eqTrans (headEq _ _)

def changeRow (ej : Proof Δ (.eq j i)) (ev : Proof Δ (.eq v x))
    (old : Proof Δ (tracked k L s d j v)) : Proof Δ (tracked k L s d i x) := by
  have rest := Proof.conjRight old
  have facts := Proof.conjRight (Proof.conjRight rest)
  exact .conjIntro (.conjLeft old)
    (.conjIntro ((mapTwo (Inputs.check Ledger.Block.test) (mapOne .succ ej.symmEq)
      (.refl _)).eqTrans (.conjLeft rest))
    (.conjIntro ((mapTwo (Inputs.check Steps.test) ej.symmEq (.refl _)).eqTrans
      (.conjLeft (.conjRight rest)))
    (.conjIntro (Ledger.reindexTag ev (.conjLeft facts))
      (reindex (mapTwo .add (.refl _) ej) ev (.conjRight facts)))))

def copiedReply (k : Nat) (N p log L s u w a d z : Term n) (term : Aux.Num) :=
  reply N p s log L (frame k u w) a (val (num term)) d (Truth.value (frame k u w) term)
    (token k u z)

def rebuild (N p log : Term n) {term : Aux.Num}
    (eq : Proof Δ (.eq s (state k ar u b q)))
    (hit : Proof Δ (Travel.slot (Env.obj w) a x))
    (owner : Proof Δ (inBoard k b (Bank.owner z)))
    (old : Proof Δ (tracked k L s d (Truth.value w term) (image k u (Ledger.Facts.pt w a)))) :
    Proof Δ (copiedReply k N p log L s u w a d z term) := by
  have row := changeRow (numbers k u w term) (point k u hit) old
  have facts := Proof.conjRight (Proof.conjRight (Proof.conjRight row))
  have live := Prefix.Check.live ar (moved u q owner)
  have size := mapOne Lists.size (mapOne .leftCode (mapOne .rightCode eq.symmEq))
  exact makeReply N p log (diagOf eq) (read eq row)
    (replaceBound size (mapOne .succ (ownerEq k u z).symmEq) live)
    (.conjLeft facts) (.conjRight facts)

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
