import TimeTravelZF.BoundaryTIStored
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Stored
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan TreeScan.Travel
variable {n m : Nat} {Δ : List (Formula n)} {x y g h : Term n} {P : Formula 1}

open Answers
variable {A : Signed.Formula} {key u v : Term n}

theorem substLookup (es : List Entry) (i : Nat) (key : Term n) (σ : Fin n → Term m)
    (f : Entry → Formula n) :
    (Answers.lookup key f i es).subst σ =
      Answers.lookup (key.subst σ) (fun e => (f e).subst σ) i es := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    simp only [Answers.lookup,Formula.neg,Formula.subst,
      Deduction.Permanent.Merge.Reserve.History.numberSubst,ih]

theorem substOracle (A : Signed.Formula) (key x : Term n) (σ : Fin n → Term m) :
    (oracle A key x).subst σ = oracle A (key.subst σ) (x.subst σ) := by
  simp only [oracle,truth,substLookup,substHolds,substVector]

def changeKey (e : Proof Δ (.eq key u)) (old : Proof Δ (oracle A key x)) :
    Proof Δ (oracle A u x) := by
  have atKey (t : Term n) :
      (oracle A (.var 0) (rise x)).instantiate t = oracle A t x := by
    rw [Formula.instantiate,substOracle,dropRise]; rfl
  rw [← atKey key] at old
  rw [← atKey u]
  exact .replace _ e old

def changeValue (e : Proof Δ (.eq x y)) (old : Proof Δ (oracle A key x)) :
    Proof Δ (oracle A key y) := by
  have atValue (t : Term n) :
      (oracle A (rise key) (.var 0)).instantiate t = oracle A key t := by
    rw [Formula.instantiate,substOracle,dropRise]; rfl
  rw [← atValue x] at old
  rw [← atValue y]
  exact .replace _ e old

def fact (A : Signed.Formula) : Formula 1 := oracle A (fst (.var 0)) (snd (.var 0))

theorem decode (A : Signed.Formula) (x : Term n) :
    check (fact A) x = oracle A (fst x) (snd x) := by
  simp only [check,fact,substOracle,fst,snd,Term.subst_unary,Term.subst]

def add (yes : Proof Δ (oracle A key x)) (ok : Proof Δ (valid (fact A) g)) :
    Proof Δ (valid (fact A) (push (Travel.pair key x) g)) := by
  refine save ?_ ok
  rw [decode]
  exact changeValue (pairFields.right key x).symmEq (changeKey (pairFields.left key x).symmEq yes)

def retrieve (ok : Proof Δ (valid (fact A) g)) (hit : Proof Δ (mem g (Travel.pair key x))) :
    Proof Δ (oracle A key x) := by
  have yes := get ok hit
  rw [decode] at yes
  exact changeValue (pairFields.right key x) (changeKey (pairFields.left key x) yes)

end TimeTravelZF.Inaccessible.Induction.Stored
