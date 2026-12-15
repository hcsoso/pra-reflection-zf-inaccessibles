import TimeTravelZF.NumeralRows

/-! The translation of a variable tests interpreted equality with its
input slot. The slot and the requested output can coincide. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Rows
open F Der
open TimeTravelZF.Aux.Union (tail)

variable {n m x y : Nat} {Γ : Ctx} {i : Num}

def readVariable (hx : x < n) (hy : y < n)
    (arg : represents i y ∈ Γ) (h : sameAt x y ∈ Γ)
    (bad : (represents i x).neg ∈ Γ) : Der n m Γ := by
  apply useRep arg
  apply assertSame (a := x+1) (b := 0) (by omega) (by omega)
  · exact sameTrans (a := x+1) (b := y+1) (c := 0) (by omega) (by omega) (by omega)
      (List.mem_cons_of_mem _ (moreSame h)) (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)
  exact giveRep (u := 0) (by omega) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (tail (shiftDeny (liftRep ..) bad)))

def giveVariable (hi : width i ≤ m) (hx : x < n) (hy : y < n)
    (arg : represents i y ∈ Γ) (h : represents i x ∈ Γ)
    (bad : (sameAt x y).neg ∈ Γ) : Der n m Γ := by
  apply useRep h
  have old := upMem arg
  rw [liftRep] at old
  apply useRep (tail old)
  apply assertSame (a := 1) (b := 0) (by omega) (by omega)
  · exact equivalent hi (x := 1) (y := 0) (by omega) (by omega)
      (List.mem_cons_of_mem _ (upTwo (List.mem_cons_self ..)))
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
  apply assertSame (a := x+2) (b := 0) (by omega) (by omega)
  · exact sameTrans (a := x+2) (b := 1) (c := 0) (by omega) (by omega) (by omega)
      (tail (moreSame (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
  exact sameJoin (a := x+2) (b := 0) (c := y+2) (by omega) (by omega) (by omega)
    (List.mem_cons_self ..) (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (tail (tail (tail (shiftDeny (liftSame ..) (shiftDeny (liftSame ..) bad)))))

theorem translateVariable (k x j : Nat) :
    embed (ZF.Bisimulation.templates.translate (ZF.Omega.value k x (.var j))) =
      sameAt x (j+k) := rfl

theorem translateCount (k x d : Nat) :
    embed (ZF.Bisimulation.templates.translate (ZF.Omega.value d x (count k))) =
      numeralAt k x := by
  induction k generalizing x d with
  | zero => rfl
  | succ k ih =>
    change ex (conj (embed (ZF.Bisimulation.templates.translate
      (ZF.Omega.value (d+1) 0 (count k)))) (successor (x+1) 0)) = _
    rw [ih, numeralAt]

end TimeTravelZF.Aux.Rows
