import TimeTravelZF.RepresentativeSuccessor
import TimeTravelZF.Translation

/-! A numeral is the actual existential formula of the ZF translation.
Its intermediate witnesses need not come from any one bank. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Rows
open F Der ZF.Bisimulation
open TimeTravelZF.Aux.Union (tail)

variable {n m x : Nat} {Γ : Ctx} {i : Num}

def count : Nat → Num
  | 0 => .zero
  | k+1 => .succ (count k)

theorem countWidth (k : Nat) : width (count k) = 0 := by
  induction k <;> simp [count, width, *]

def numeralAt : Nat → Nat → F
  | 0, x => vacant x
  | k+1, x => ex (conj (numeralAt k 0) (successor (x+1) 0))

theorem translateNumeral (k : Nat) :
    embed (templates.translate (ZF.Omega.numeral k)) = numeralAt k 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ex (conj (embed (templates.translate (ZF.Omega.numeral k))) (successor 1 0)) = _
    rw [ih, numeralAt]

def chooseRep (hi : width i ≤ m)
    (next : Der (n+1) m (represents i 0 :: Γ.map lift)) : Der n m Γ := by
  apply chooseRow hi
  apply cut (fitRep hi (x := 0) (by omega))
  · refine keep ?_ next
    intro X h
    exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun q => List.mem_cons_of_mem _ q))
  exact rowRep (x := 0) (by omega) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_self ..)

/-- The continuation is evaluated under one additional object binder. -/
def readNext {A : F} (hi : width i ≤ m) (hx : x < n)
    (h : ex (conj A (successor (x+1) 0)) ∈ Γ) (bad : (represents (.succ i) x).neg ∈ Γ)
    (prev : Der (n+1) m ((represents i 0).neg :: A :: successor (x+1) 0 :: Γ.map lift)) :
    Der n m Γ := by
  apply openBoth h
  refine cut (fitRep hi (x := 0) (by omega)) ?_ prev
  exact toSucc hi (x := 0) (y := x+1) (by omega) (by omega)
    (List.mem_cons_self ..) (tail (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (tail (shiftDeny (liftRep ..) bad)))

def giveNext {A : F} (hi : width i ≤ m) (hx : x < n)
    (h : represents (.succ i) x ∈ Γ) (bad : (ex (conj A (successor (x+1) 0))).neg ∈ Γ)
    (prev : Der (n+1) m (A.neg :: represents i 0 :: Γ.map lift)) :
    Der n m Γ := by
  apply chooseRep hi
  apply instanceAt (A := (conj A (successor (x+1) 0)).rename (ZF.up Nat.succ))
    (Nat.succ_pos _) (List.mem_cons_of_mem _ (upMem bad))
  rw [cancel]
  apply split (List.mem_cons_self ..)
  · refine keep ?_ prev
    intro X p
    exact List.mem_cons.mpr ((List.mem_cons.mp p).imp_right (fun q => List.mem_cons_of_mem _ q))
  have rep := upMem h
  rw [liftRep] at rep
  exact fromSucc hi (x := 0) (y := x+1) (by omega) (by omega)
    (tail (List.mem_cons_self ..)) (List.mem_cons_of_mem _ (tail rep)) (List.mem_cons_self ..)

def readNumeral {n m x : Nat} {Γ : Ctx} (k : Nat) (hx : x < n) (h : numeralAt k x ∈ Γ)
    (bad : (represents (count k) x).neg ∈ Γ) : Der n m Γ := by
  cases k with
  | zero => exact toZero hx h bad
  | succ k =>
    apply readNext (i := count k) (A := numeralAt k 0) (by simp [countWidth]) hx h bad
    exact readNumeral k (x := 0) (by omega) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_self ..)

def giveNumeral {n m x : Nat} {Γ : Ctx} (k : Nat) (hx : x < n) (h : represents (count k) x ∈ Γ)
    (bad : (numeralAt k x).neg ∈ Γ) : Der n m Γ := by
  cases k with
  | zero => exact fromZero hx h bad
  | succ k =>
    apply giveNext (i := count k) (A := numeralAt k 0) (by simp [countWidth]) hx h bad
    exact giveNumeral k (x := 0) (by omega) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_self ..)

end TimeTravelZF.Aux.Rows
