import TimeTravelZF.PowerRepresentative

/-! The candidate X may have raw members outside a. Agreement uses
interpreted inclusion to replace each of them by a member of a. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Power
open F Der Agreement
open TimeTravelZF.Aux.Union (tail)

variable {n m x a q u : Nat} {Γ : Ctx}

theorem morePos {A B : F} (h : belongsAt u x ∈ Γ) :
    belongsAt (u+1) (x+1) ∈ A :: B :: Γ.map lift := by
  rw [← liftBelongs]
  exact upTwo h

def intoRep (hx : x < n) (ha : a < n) (hu : u < n) (hq : q < n)
    (h : rep q a x ∈ Γ) (lt : prec a q ∈ Γ) (sub : incl x a ∈ Γ)
    (yes : belongsAt u x ∈ Γ) (no : (belongsAt u q).neg ∈ Γ) : Der n m Γ := by
  apply applyIncl hu sub yes
  apply openBelongs (i := u) (j := a) (List.mem_cons_self ..)
  apply assertMem (i := 0) (j := q+1) (by omega) (by omega)
  · apply assertSame (a := 0) (b := u+1) (by omega) (by omega)
    · exact sameSymm (a := u+1) (b := 0) (by omega) (by omega)
        (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (List.mem_cons_self ..)
    apply assertBelongs (i := 0) (j := x+1) (by omega) (by omega)
    · exact transportLeft (k := 0) (i := u+1) (j := x+1) (by omega) (by omega)
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        (List.mem_cons_of_mem _ (tail (morePos (List.mem_cons_of_mem _ yes))))
        (List.mem_cons_self ..)
    exact putRep (a := a+1) (q := q+1) (x := x+1) (by omega)
      (List.mem_cons_of_mem _ (tail (upRep (List.mem_cons_of_mem _ h))))
      (List.mem_cons_of_mem _ (tail (upTwo (List.mem_cons_of_mem _ lt))))
      (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..))) (List.mem_cons_self ..)
      (tail (List.mem_cons_self ..))
  exact fromWitness (i := u+1) (j := q+1) (u := 0) (by omega) (List.mem_cons_self ..)
    (tail (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (moreDenied (List.mem_cons_of_mem _ no)))

def fromRep (hu : u < n) (h : rep q a x ∈ Γ)
    (yes : belongsAt u q ∈ Γ) (no : (belongsAt u x).neg ∈ Γ) : Der n m Γ := by
  apply openBelongs yes
  apply unpackRep (z := 0) (by omega) (upRep h) (List.mem_cons_self ..)
  exact transportLeft (i := 0) (k := u+1) (j := x+1) (by omega) (by omega)
    (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (tail (moreDenied no))

def agrees (hx : x < n) (ha : a < n) (hq : q < n)
    (h : rep q a x ∈ Γ) (lt : prec a q ∈ Γ) (sub : incl x a ∈ Γ)
    (bad : (agree x q).neg ∈ Γ) : Der n m Γ := by
  unfold agree at bad
  apply denyAll bad
  apply split (List.mem_cons_self ..)
  · apply denyImp (List.mem_cons_self ..)
    exact intoRep (x := x+1) (a := a+1) (q := q+1) (u := 0) (by omega) (by omega) (by omega) (by omega)
      (tail (upRep h)) (tail (upTwo lt)) (tail (upIncl sub))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply denyImp (List.mem_cons_self ..)
    exact fromRep (u := 0) (by omega) (tail (upRep h))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def represents (hx : x < n) (ha : a < n) (hq : q < n)
    (h : rep q a x ∈ Γ) (lt : prec a q ∈ Γ) (sub : incl x a ∈ Γ)
    (bad : (sameAt x q).neg ∈ Γ) : Der n m Γ := by
  have fit : (agree x q).Fits n m := by
    have left : (belongsAt 0 (x+1)).Fits (n+1) m := fitBelongs (by omega) (by omega)
    have right : (belongsAt 0 (q+1)).Fits (n+1) m := fitBelongs (by omega) (by omega)
    simp only [agree, all, F.iff, imp, Fits, num, obj] at left right ⊢
    omega
  apply cut fit
  · exact sameOfAgree hx hq (List.mem_cons_self ..) (List.mem_cons_of_mem _ bad)
  · exact agrees hx ha hq (List.mem_cons_of_mem _ h) (List.mem_cons_of_mem _ lt)
      (List.mem_cons_of_mem _ sub) (List.mem_cons_self ..)

end TimeTravelZF.Aux.Power
