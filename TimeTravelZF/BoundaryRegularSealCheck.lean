import TimeTravelZF.BoundaryRegularCheck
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

namespace Regularity
variable {driver : Program 3} {X Y Z I : Term n}

variable {T U V M O W D₀ F₀ G₀ L₀ P₀ R₀ : Term n} {check : Program 3}

/-- The live input holds budget, log, board and the label table.
The witness supplies the two representatives, the supporting roof,
its record, the two history outputs and the frozen page data. -/
def unpackSeal (check : Program 3) (k : Nat) (z t : Term n) :=
  let live := fst (fst t)
  let support := snd (fst t)
  let archive := fst (snd t)
  let insert := snd (snd t)
  sealAt check k (fst (fst z)) (snd (fst z)) (fst (snd z))
    (fst (fst live)) (snd (fst live)) (fst (snd live))
    (fst (fst support)) (snd (fst support)) (fst (snd support)) (snd (snd support))
    (fst (snd (snd live))) (snd (snd (snd live)))
    (fst archive) (fst (snd archive)) (snd (snd archive))
    (fst (fst insert)) (snd (fst insert)) (fst (snd insert)) (snd (snd z)) (snd (snd insert))

def sealSchema (check : Program 3) (k : Nat) : Formula 2 := unpackSeal check k (.var 0) (.var 1)
def sealCode (check : Program 3) (k : Nat) := Inputs.Test.code (sealSchema check k)

theorem sealFree (check : Program 3) (k : Nat) : QuantifierFree (sealSchema check k) := by
  repeat first | apply QuantifierFree.conj | apply QuantifierFree.eq

set_option maxHeartbeats 900000 in
theorem sealSubst (check : Program 3) (k : Nat) (z t : Term n) :
    (sealSchema check k).subst (args z t) = unpackSeal check k z t := by
  simp only [sealSchema,unpackSeal,sealAt,stored,inBoard,width,Internal.lower,down,
    mem,pair,fst,snd,Return.ordinary,Return.same,dot,Travel.slot,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_ternary,Term.subst_one,
    Term.subst_zero,Term.subst]
  all_goals rfl

def readSeal (ok : Proof Δ (Inputs.ok (sealCode check k) z t)) :
    Proof Δ (unpackSeal check k z t) := by
  rw [← sealSubst]
  exact (Inputs.Test.correct (args z t) (sealFree check k)).take ok

def giveSeal (h : Proof Δ (unpackSeal check k z t)) :
    Proof Δ (Inputs.ok (sealCode check k) z t) := by
  rw [← sealSubst] at h
  exact (Inputs.Test.correct (args z t) (sealFree check k)).give h

end Regularity
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
