import TimeTravelZF.BoundaryHeightsBoard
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

namespace Region
open Travel.Agreement.ProofTree.Depth

namespace Heights
open Travel.Inputs.Archive
variable {dst : Row n}


def pageSchema (k : Nat) : Formula 2 := board k (.var 0)
def pageTest (k : Nat) := Inputs.Test.code (pageSchema k)
def archive (k : Nat) (p : Term n) := Entries.allAt (pageTest k) p .zero
def state (k : Nat) (p b : Term n) := Formula.conj (board k b) (archive k p)

theorem pageFree (k : Nat) : QuantifierFree (pageSchema k) := .eq _ _
theorem pageInst (k : Nat) (b : Term n) :
    (pageSchema k).subst (Travel.Agreement.ProofTree.Path.binaryArgs b .zero) = board k b := by
  simp only [pageSchema,board,rows,Entries.allAt,Inputs.passes,Inputs.bad,size,pair,fst,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  rfl

def page (ok : Proof Δ (archive k p)) (hit : Proof Δ (Travel.slot p i u)) :
    Proof Δ (board k u) := by
  rw [← pageInst]
  exact (Inputs.Test.correct _ (pageFree k)).take (Entries.get ok hit)

def givePage (ok : Proof Δ (board k b)) : Proof Δ (Entries.valid (pageTest k) .zero b) := by
  rw [← pageInst] at ok
  exact (Inputs.Test.correct _ (pageFree k)).give ok

def movePages (log : Proof Δ (.eq q p)) (ok : Proof Δ (archive k p)) : Proof Δ (archive k q) :=
  (mapTwo (Inputs.check (Entries.step (pageTest k))) (mapOne Lists.size log)
    (mapTwo .pairCode log (.refl _))).eqTrans ok

def store (ok : Proof Δ (state k p b)) : Proof Δ (archive k (savedPage p b)) :=
  movePages (extendEq _ _).symmEq (Entries.append (.conjRight ok) (givePage (.conjLeft ok)))

def rewriteState (log : Proof Δ (.eq q p)) (eq : Proof Δ (.eq u b))
    (ok : Proof Δ (state k p b)) : Proof Δ (state k q u) :=
  .conjIntro (change (mapOne .leftCode eq) (.conjLeft ok)) (movePages log (.conjRight ok))

def initial (k : Nat) (N : Term n) : Proof Δ (state k .zero (opening k N)) :=
  .conjIntro (change (pairFields.left _ _) (Entries.nil _ _)) (Entries.nil _ _)

def replaceControls (t : Term n) (ok : Proof Δ (state k p (Target.body d g m s))) :
    Proof Δ (state k p (Target.body d g m t)) :=
  .conjIntro (change ((pairFields.left _ _).eqTrans (pairFields.left _ _).symmEq) (.conjLeft ok))
    (.conjRight ok)

def travel (guard : Return.Guards Δ k N p b x z s j a d u v w)
    (old : Proof Δ (state k p b)) :
    Proof Δ (state k p (output k u b (fields a d v j z))) :=
  .conjIntro (paste _ (.conjLeft old) (page (.conjRight old) guard.past)) (.conjRight old)

def birth (N c f e : Term n) (old : Proof Δ (state k p b))
    (le : Proof Δ (Internal.lower (.numeral k) i)) :
    Proof Δ (state k (savedPage p b) (afterBirth k N p b c (tag i f e))) := by
  have eq := (sameDots (Δ := Δ) k N p b c i f e).eqTrans (appendEq _ _ _ _ _ _ _ _)
  exact .conjIntro (change (eq.eqTrans (extendEq _ _).symmEq)
    (Entries.append (.conjLeft old) (give (replaceBound (.refl _) (pairFields.left _ _).symmEq le))))
    (store old)

end Heights

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
