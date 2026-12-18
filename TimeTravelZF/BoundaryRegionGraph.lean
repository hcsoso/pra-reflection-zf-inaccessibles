import TimeTravelZF.BoundaryRegionAuto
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


def append (left : Proof Δ (valid k b g)) (right : Proof Δ (valid k b h)) :
    Proof Δ (valid k b (cat g h)) := by
  refine build ?_
  intro P i j hit
  exact Color.splitCat hit (read (PRA.under _ (PRA.under P left)) assumeEq)
    (read (PRA.under _ (PRA.under P right)) assumeEq)

def extend (ok : Proof Δ (valid k b g))
    (grow : ∀ {P : Formula n} {x : Term n}, Proof (P :: Δ) (inBoard k b x) →
      Proof (P :: Δ) (inBoard k u x))
    (preserve : ∀ {Γ : List (Formula n)} {x a : Term n},
      Proof Γ (Return.ordinary k b x a) → Proof Γ (Return.ordinary k u x a)) :
    Proof Δ (valid k u g) := by
  refine build ?_
  intro P x y hit
  have old := read (PRA.under P ok) hit
  have hx := Proof.conjLeft old
  have hy := Proof.conjLeft (Proof.conjRight old)
  have lx := transport hx (grow hx) (Identity.intro hx (grow hx) (Identity.keep hx preserve))
  have ly := transport hy (grow hy) (Identity.intro hy (grow hy) (Identity.keep hy preserve))
  exact .conjIntro (grow hx) (.conjIntro (grow hy)
    (replaceBound (.conjRight ly) (.conjLeft lx) (.conjRight (.conjRight old))))

def onDots (ok : Proof Δ (valid k b g))
    (eq : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (fst u) (fst b))) :
    Proof Δ (valid k u g) := by
  refine extend ok ?_ ?_
  · intro P x hx
    have len := (widthEq (Δ := P :: Δ) k u).eqTrans
      ((mapTwo .add (.refl _) (mapOne Lists.size eq)).eqTrans (widthEq k b).symmEq)
    exact replaceBound len.symmEq (.refl _) hx
  · intro Γ x a hit
    have le := ordinaryBound hit
    exact (Return.readEq u le).eqTrans ((mapTwo Lists.lookup eq (.refl _)).eqTrans
      ((Return.readEq b le).symmEq.eqTrans hit))

def close (graph : Proof Δ (.eq (parts b) (closedGraph k u g a)))
    (eq : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (fst b) (fst u)))
    (ok : Proof Δ (Identity.coherent k b)) (raw : Proof Δ (valid k b a)) :
    Proof Δ (board k b) :=
  saturate (graph.eqTrans (Permanent.closeEq _ _ _ _)) ok (append raw (onDots (autoValid k u) eq))

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
