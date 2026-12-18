import TimeTravelZF.BoundaryGenerateStep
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

def entryCode (k : Nat) (policy : Program 3) : Program 2 :=
  let now := stream k policy
  let op := policy.apply₃ (.proj 0) now (.proj 1)
  pairCode.apply₂ now (rightCode.apply₁ (rightCode.apply₁ op))

def entryEq (k : Nat) (policy : Program 3) (g i : Term n) :
    Proof Δ (.eq (.binary (entryCode k policy) i g)
      (pair (word k policy g i) (raw (choiceAt k policy g i)))) := by
  let ys := args i g
  have op := ternaryComp (Δ := Δ) policy (.proj 0) (stream k policy) (.proj 1) ys
    (.equation (.proj 0 ys)) (.refl _) (.equation (.proj 1 ys))
  exact binaryComp .pairCode (stream k policy) _ ys (.refl _)
    (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys op))

/-- Index J is included so the last checked move has a destination.
Its outgoing command is never tested. -/
def table (k : Nat) (policy : Program 3) (g J : Term n) :=
  pair (fst g) (mapped (entryCode k policy) (indices (.unary .succ J)) g)

def generator (k : Nat) (policy : Program 3) : Program 2 :=
  Inputs.Test.term (table k policy (.var 0) (.var 1))

def generateEq (k : Nat) (policy : Program 3) (g J : Term n) :
    Proof Δ (.eq (.binary (generator k policy) g J) (table k policy g J)) := by
  have eq : (table k policy (.var 0) (.var 1)).subst (args g J) = table k policy g J := by
    simp only [table,mapped,indices,pair,fst,Term.subst_binary,Term.subst_unary,Term.subst]
    all_goals rfl
  exact eq ▸ Inputs.Test.termEq (Δ := Δ) (args g J) (table k policy (.var 0) (.var 1))

def readback (k : Nat) (policy : Program 3) (g : Term n) (le : Proof Δ (Internal.lower J i)) :
    Proof Δ (.eq (pageAt (table k policy g J) i)
      (pair (word k policy g i) (raw (choiceAt k policy g i)))) := by
  have wide := fitOfGap ((succAdd _ _).eqTrans (mapOne .succ le))
  have found := Inputs.value (mappedSlot (entryCode k policy) g (Travel.Agreement.rangeSlot wide))
  exact (mapTwo getDefault (pairFields.right _ _) (.refl _)).eqTrans
    (found.eqTrans (entryEq k policy g i))

def registers (g i : Term n) := fst (pageAt g i)

def wordEq (k : Nat) (policy : Program 3) (g : Term n) (le : Proof Δ (Internal.lower J i)) :
    Proof Δ (.eq (registers (table k policy g J) i) (word k policy g i)) :=
  leftField (readback k policy g le)

def initialRow (k : Nat) (policy : Program 3) (g J : Term n) :
    Proof Δ (matchesRow (row (table k policy g J) .zero) (seedRow k (table k policy g J) (prior g))) := by
  have e := (wordEq (Δ := Δ) k policy g (J := J) (fitOfGap (zeroAdd J))).eqTrans (zeroEq k policy g)
  have start := e.eqTrans (mapTwo (seed k) (pairFields.left (fst g)
    (mapped (entryCode k policy) (indices (.unary .succ J)) g)).symmEq (.refl _))
  exact decodeEq (t := registers (table k policy g J) .zero)
    (start.eqTrans (seedEq k _ _))

def updateRow (k : Nat) (policy : Program 3) (g : Term n)
    (le : Proof Δ (Internal.lower J (.unary .succ i))) :
    let T := table k policy g J
    Proof Δ (.eq (registers T (.unary .succ i))
      (compute k (fst T) (registers T i) (choiceAt k policy g i))) := by
  let T := table k policy g J
  have top : Proof Δ (.eq (fst T) (fst g)) := pairFields.left _ _
  have step := (wordEq k policy g le).eqTrans (nextEq k policy g i)
  have changed := mapThree (updateCode k) top.symmEq (wordEq k policy g (withinPrev le)).symmEq
    (.refl (choiceAt k policy g i))
  exact step.eqTrans (changed.eqTrans (updateEq _ _ _ _))

end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
