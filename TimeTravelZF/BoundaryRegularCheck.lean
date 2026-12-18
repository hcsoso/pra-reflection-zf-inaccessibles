import TimeTravelZF.BoundaryRegularRestart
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

/-- Recover agreement witnesses from the actual histories instead of
trusting two proposed representatives. A zero read is allowed only
when the underlying slot exists. -/
def representative (v I : Term n) := Env.get (Return.history v) I

def endpoint (k : Nat) (b v I A : Term n) :=
  let O := representative v I
  Formula.conj (Inputs.inRange (Return.history v) I)
    (.conj (inBoard k b A) (.conj (inBoard k b O) (Return.same b O A)))

def agreement (k : Nat) (u b a v I A B : Term n) :=
  Formula.conj (endpoint k u v I A) (endpoint k b a I B)

def recover (h : Proof Δ (agreement k u b a v I A B)) :
    Parameter Δ k u b a v A B := by
  have left := Proof.conjLeft h
  have right := Proof.conjRight h
  have lft := Proof.conjRight (.conjRight left)
  have rgt := Proof.conjRight (.conjRight right)
  exact ⟨I,representative v I,representative a I,
    ⟨.conjLeft lft,.conjLeft rgt,Inputs.available (.conjLeft left),Inputs.available (.conjLeft right)⟩,
    .conjLeft (.conjRight left),.conjLeft (.conjRight right),.conjRight lft,.conjRight rgt⟩

/-- The first input holds the two boards and the two dot records.
The second holds the parameter index and its representatives. -/
def unpackAgreement (k : Nat) (z t : Term n) :=
  agreement k (fst (fst z)) (snd (fst z)) (fst (snd z)) (snd (snd z))
    (fst t) (fst (snd t)) (snd (snd t))

def agreementSchema (k : Nat) : Formula 2 := unpackAgreement k (.var 0) (.var 1)
def agreementCode (k : Nat) := Inputs.Test.code (agreementSchema k)

theorem agreementFree (k : Nat) : QuantifierFree (agreementSchema k) :=
  .conj (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))
    (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))

theorem agreementSubst (k : Nat) (z t : Term n) :
    (agreementSchema k).subst (args z t) = unpackAgreement k z t := by
  simp only [agreementSchema,unpackAgreement,agreement,endpoint,representative,Inputs.inRange,
    Return.history,Return.same,Env.get,inBoard,width,Internal.lower,mem,size,pair,fst,snd,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst]
  all_goals rfl

def checkedParameter (ok : Proof Δ (Inputs.ok (agreementCode k) z t)) :
    Parameter Δ k (fst (fst z)) (snd (fst z)) (fst (snd z)) (snd (snd z))
      (fst (snd t)) (snd (snd t)) := by
  have h := (Inputs.Test.correct (args z t) (agreementFree k)).take ok
  rw [agreementSubst] at h
  exact recover h

def giveAgreement (h : Proof Δ (unpackAgreement k z t)) :
    Proof Δ (Inputs.ok (agreementCode k) z t) := by
  rw [← agreementSubst] at h
  exact (Inputs.Test.correct (args z t) (agreementFree k)).give h

end Regularity
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
