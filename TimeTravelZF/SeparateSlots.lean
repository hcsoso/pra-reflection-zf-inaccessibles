import TimeTravelZF.SeparateInsert

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Separate
open Script.Scan ZF.Bisimulation Lowering Witness
open Source.Family (arg lawP atom comparisonP)
open Source.Schema (selectP selectMatrix liftRaw extract single)
open Source.Skeleton (selectRaw)
open Source.Clause (extend renderP)
local notation "C" => Source.Matrix.cons

variable {a b x y d k : Term n} {xs : Fin 2 → Term n}
variable {p u v g h f l : Program 2} {q : Program 3}

open Source.Schema (offset)

/-- At a hole the distinguished index may be any numeral. The remaining
parameters are shifted from the old ambient depth to the new one. -/
structure Change (s : Program 2) (c j d e : Nat) (σ : Nat → Nat) where
  index : ∀ {m : Nat} {Γ : List (Formula m)} (i : Nat), Slot Γ s c j i (σ i)
  tail : ∀ {m : Nat} {Γ : List (Formula m)} (x : Term m),
    Proof Γ (.eq (Fusion.action s c j (.binary .add x (.numeral (d+1))))
      (.binary .add x (.numeral (e+1))))

variable {s : Program 2} {c j l m : Nat} {σ : Nat → Nat}

def Change.below (h : Change s c j l m σ) : Change s (c+1) j (l+1) (m+1) (ZF.up σ) where
  index := by
    intro n Γ i
    cases i with
    | zero => exact Rename.boundZero _ _ _
    | succ i =>
      exact (Rename.underSucc s (.numeral i) (.numeral c) (.numeral j)).eqTrans
        (mapOne .succ (h.index i))
  tail := by
    intro n Γ x
    have t := addSucc (Δ := Γ) x (.numeral (l+1))
    exact (mapThree (underBinders s) t (.refl _) (.refl _)).eqTrans
      ((Rename.underSucc s _ _ _).eqTrans
        ((mapOne .succ (h.tail x)).eqTrans (addSucc x (.numeral (m+1))).symmEq))

def lifting (l : Nat) : Change liftIndex 0 0 l (l+1) Nat.succ where
  index := fun i => raises i
  tail := fun x => (Fusion.liftBase _).eqTrans (addSucc x _).symmEq

def opening (l j : Nat) : Change instantiateIndex 0 j (l+1) l (ZF.push j id) where
  index := by
    intro n Γ i
    cases i with
    | zero => exact (Rename.underZero _ _ _).eqTrans ((Inst.indexEq _ _).eqTrans (zeroBranch _ _))
    | succ i =>
      exact (Rename.underZero _ _ _).eqTrans
        ((Inst.indexEq _ _).eqTrans ((succBranch _ _ _).eqTrans (predSucc _)))
  tail := fun x => (Rename.underZero _ _ _).eqTrans
    ((mapTwo instantiateIndex (addSucc x (.numeral (l+1))) (.refl _)).eqTrans
      ((Inst.indexEq _ _).eqTrans ((succBranch _ _ _).eqTrans (predSucc _))))

def Change.scheme (h : Change s c j l m σ) (i : Nat) : Fusion.Scheme :=
  Fusion.selectScheme i (l+1) (σ i) (m+1) s c j (h.index i) h.tail

def anyBound (i l : Nat) : Raise.Bound (selectP i l) (i+l) := by
  apply Transfer.prependBound (by omega)
  intro n Γ x b
  exact extendBound (Raise.addLeft x (Raise.numeralLe l (i+l) (by omega))) (Transfer.offsetBound l x b)

def moveHole (h : Change s c j l m σ) (i : Nat)
    (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    On Δ xs s c j (TriggerKeys.embedCode.apply₁ (Source.Skeleton.hole seed i l))
      (TriggerKeys.embedCode.apply₁ (Source.Skeleton.hole seed (σ i) m)) :=
  Witness.change (filled i l sc e) (filled (σ i) m sc e)
    (fuse (h.scheme i) (anyBound i (l+1)) sc)

end TreeScan.Separate

end TimeTravelZF.Aux.Replay.Numeric.Internal
