import TimeTravelZF.BoundaryTableNestedLinkedBookSeed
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


def schema (k : Nat) : Formula 2 := Internal.lower (.numeral k) (fst (.var 0))
def test (k : Nat) := Inputs.Test.code (schema k)
def rows (k : Nat) (g : Term n) := Entries.allAt (test k) g .zero
def board (k : Nat) (b : Term n) := rows k (fst b)
theorem free (k : Nat) : QuantifierFree (schema k) := .eq _ _
theorem number (k : Nat) (σ : Fin 2 → Term n) :
    (Term.numeral k).subst σ = Term.numeral k := by
  induction k with
  | zero => exact Term.subst_zero σ
  | succ k ih => simp only [Term.numeral,Term.subst_unary,ih]

theorem inst (k : Nat) (a : Term n) :
    (schema k).subst (Travel.Agreement.ProofTree.Path.binaryArgs a .zero) =
      Internal.lower (.numeral k) (fst a) := by
  simp only [schema,Internal.lower,fst,Formula.subst,Term.subst_binary,Term.subst_unary,number,Term.subst]
  rfl

def get (old : Proof Δ (rows k g)) (slot : Proof Δ (Travel.slot g j a)) :
    Proof Δ (Internal.lower (.numeral k) (fst a)) := by
  rw [← inst]
  exact (Inputs.Test.correct _ (free k)).take (Entries.get old slot)

def give (bound : Proof Δ (Internal.lower (.numeral k) (fst a))) :
    Proof Δ (Entries.valid (test k) .zero a) := by
  rw [← inst] at bound
  exact (Inputs.Test.correct _ (free k)).give bound

def change (eq : Proof Δ (.eq g h)) (old : Proof Δ (rows k h)) : Proof Δ (rows k g) :=
  (mapTwo (Inputs.check (Entries.step (test k))) (mapOne Lists.size eq)
    (mapTwo .pairCode eq (.refl _))).eqTrans old

def boundAt (old : Proof Δ (board k b)) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (Internal.lower (.numeral k) (level k b x)) := by
  refine casesOf (P := Internal.lower x (.numeral k)) (Q := upper x (.numeral k))
    (Internal.compare x (.numeral k)) ?_ ?_
  · have le : Proof (Internal.lower x (.numeral k) :: Δ) (Internal.lower x (.numeral k)) := assumeEq
    have hit := actualSlot (PRA.under _ hx) le
    have slot := (Return.readEq b le).symmEq.eqTrans hit
    exact replaceBound (.refl _) (rawLevel hit).symmEq (get (PRA.under _ old) slot)
  · have lt : Proof (upper x (.numeral k) :: Δ) (slotBound k x) := PairRange.strictBound assumeEq
    exact replaceBound (.refl _) (levelAt _ lt).symmEq lt

def collect (step : ∀ {P : Formula n} {a : Term n}, Proof (P :: Δ) (mem (fst b) a) →
    Proof (P :: Δ) (Internal.lower (.numeral k) (fst a))) : Proof Δ (board k b) :=
  Entries.build (.impIntro (give (step (Color.slotMem (Inputs.available assumeEq)))))

def paste (q : Term n) (old : Proof Δ (board k b)) (saved : Proof Δ (board k u)) :
    Proof Δ (board k (output k u b q)) := by
  refine collect ?_
  intro P a hit
  have src := changeMem (boardDots k u b q).symmEq hit
  refine Color.splitCat src ?_ ?_
  · exact get (PRA.under _ (PRA.under P saved)) (Travel.Reindex.search assumeEq)
  · have back := Color.unmap (Machine.Trip.carry k) (fst b) (limits u q)
      (x := a) (Δ := mem (mapped (Machine.Trip.carry k) (fst b) (limits u q)) a :: P :: Δ) assumeEq
    have eq := (mapOne .leftCode (Proof.conjRight back)).eqTrans (carryLevel _ _ _)
    exact replaceBound (.refl _) eq.symmEq
      (get (PRA.under _ (PRA.under P old)) (Inputs.available (.conjLeft back)))

end Heights

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
