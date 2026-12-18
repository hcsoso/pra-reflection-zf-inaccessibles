import TimeTravelZF.BoundaryIdentityTrip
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

namespace Identity
open Travel.Agreement.ProofTree.Depth
variable {T U V M O W X Y Z I : Term n}

open Travel.Inputs.Archive
namespace Picture

def rowSchema (k : Nat) : Formula 3 := recordAt k (.var 0) (.var 1) (.var 2)
theorem rowFree (k : Nat) : QuantifierFree (rowSchema k) := .conj (.eq _ _) (.eq _ _)
theorem rowInst (k : Nat) (p b a : Term n) :
    (rowSchema k).subst (triple p b a) = recordAt k p b a := by
  simp only [rowSchema,recordAt,valid,Inputs.inRange,Inputs.passes,Inputs.bad,data,
    Return.tick,Return.history,Internal.lower,Env.get,size,pair,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,Term.subst]
  all_goals rfl

def rowCode (k : Nat) := Inputs.Test.code (rowSchema k)
def rowTest (k : Nat) : Program 2 :=
  (rowCode k).apply₃ (leftCode.apply₁ (.proj 1)) (rightCode.apply₁ (.proj 1)) (.proj 0)

def rowEq (k : Nat) (p b a : Term n) :
    Proof Δ (.eq (.binary (rowTest k) a (pair p b)) (.ternary (rowCode k) p b a)) := by
  let ys := args a (pair p b)
  have eq : Proof Δ (.eq (.app (.proj 1) ys) (pair p b)) := .equation (.proj 1 ys)
  exact ternaryComp _ _ _ _ ys (Target.left eq) (Target.right eq) (.equation (.proj 0 ys))

def all (k : Nat) (p b : Term n) := Entries.allAt (rowTest k) (fst b) (pair p b)
def get (ok : Proof Δ (all k p b)) (hit : Proof Δ (Travel.slot (fst b) i a)) :
    Proof Δ (recordAt k p b a) := by
  rw [← rowInst]
  exact (Inputs.Test.correct _ (rowFree k)).take ((rowEq _ _ _ _).symmEq.eqTrans (Entries.get ok hit))

def giveRow (h : Proof Δ (recordAt k p b a)) :
    Proof Δ (Entries.valid (rowTest k) (pair p b) a) := by
  rw [← rowInst] at h
  exact (rowEq _ _ _ _).eqTrans ((Inputs.Test.correct _ (rowFree k)).give h)

def collect (step : ∀ {P : Formula n} {a : Term n}, Proof (P :: Δ) (mem (fst b) a) →
    Proof (P :: Δ) (recordAt k p b a)) : Proof Δ (all k p b) :=
  Entries.build (.impIntro (giveRow (step (Color.slotMem (Inputs.available assumeEq)))))

def change (e : Proof Δ (.eq a d)) (old : Proof Δ (recordAt k p b d)) :
    Proof Δ (recordAt k p b a) := by
  rw [← rowInst] at old ⊢
  exact (Inputs.Test.correct _ (rowFree k)).take
    ((mapThree (rowCode k) (.refl _) (.refl _) e).eqTrans
      ((Inputs.Test.correct _ (rowFree k)).give old))

def lookup (ok : Proof Δ (all k p b)) (hit : Proof Δ (Return.ordinary k b x a)) :
    Proof Δ (recordAt k p b a) :=
  get ok ((Return.readEq _ (ordinaryBound hit)).symmEq.eqTrans hit)

end Picture

def board (k : Nat) (p b : Term n) := Formula.conj (coherent k b) (Picture.all k p b)
def boardSchema (k : Nat) : Formula 2 := board k (.var 1) (.var 0)
theorem boardFree (k : Nat) : QuantifierFree (boardSchema k) := .conj (.eq _ _) (.eq _ _)
theorem boardInst (k : Nat) (p b : Term n) :
    (boardSchema k).subst (args b p) = board k p b := by
  simp only [boardSchema,board,coherent,good,Color.valid,view,colors,mapped,indices,width,parts,
    Picture.all,Entries.allAt,Inputs.passes,Inputs.bad,size,pair,fst,snd,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  all_goals rfl

def archive (k : Nat) (p : Term n) := Entries.allAt (Inputs.Test.code (boardSchema k)) p p
def state (k : Nat) (p b : Term n) := Formula.conj (board k p b) (archive k p)
def page (ok : Proof Δ (archive k p)) (hit : Proof Δ (Travel.slot p i u)) :
    Proof Δ (board k p u) := by
  rw [← boardInst]
  exact (Inputs.Test.correct _ (boardFree k)).take (Entries.get ok hit)

def tripCoherent (guard : Return.Guards Δ k N p b x z s j a d u v w)
    (old : Proof Δ (state k p b)) :
    Proof Δ (coherent k (output k u b (fields a d v j z))) := by
  have saved := page (.conjRight old) guard.past
  have live := Proof.conjRight (.conjLeft old)
  exact trip guard (.conjLeft (.conjLeft old)) (.conjLeft saved)
    (Picture.lookup (.conjRight saved) guard.pivot)
    (Picture.lookup live guard.key) (Picture.lookup live guard.marker)

end Identity
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
