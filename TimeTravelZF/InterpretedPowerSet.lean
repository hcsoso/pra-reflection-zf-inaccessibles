import TimeTravelZF.PowerAgreement

/-! Filter a fixed roof by raw inclusion. For the reverse implication
insert a representative using the later parameter X. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Power
open F Der Agreement
open TimeTravelZF.Aux.Union (tail)

variable {n m a b p x q u : Nat} {Γ : Ctx}

def throughSubset (sub : subset q a ∈ Γ)
    (yes : belongsAt u q ∈ Γ) (no : (belongsAt u a).neg ∈ Γ) : Der n m Γ := by
  apply openBelongs yes
  apply useAll (A := (mem 0 (q+2)).imp (mem 0 (a+2))) (Nat.succ_pos _) (upTwo sub)
  apply useImp (A := mem 0 (q+1)) (B := mem 0 (a+1)) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact fromWitness (i := u+1) (j := a+1) (u := 0) (by omega) (List.mem_cons_self ..)
    (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (tail (moreDenied no))

def included (hx : x < n) (hq : q < n)
    (eq : sameAt x q ∈ Γ) (sub : subset q a ∈ Γ) (bad : (incl x a).neg ∈ Γ) : Der n m Γ := by
  unfold incl at bad
  apply challenge bad
  apply assertBelongs (i := 0) (j := q+1) (by omega) (by omega)
  · exact transportRight (i := 0) (j := x+1) (l := q+1) (by omega) (by omega) (by omega)
      (List.mem_cons_of_mem _ (moreSame eq)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_self ..)
  exact throughSubset (u := 0) (a := a+1) (q := q+1)
    (List.mem_cons_of_mem _ (upTwo sub)) (List.mem_cons_self ..) (tail (List.mem_cons_self ..))

def forward (hx : x < n) (h : screen p b a ∈ Γ) (yes : belongsAt x p ∈ Γ)
    (no : (incl x a).neg ∈ Γ) : Der n m Γ := by
  apply openBelongs yes
  apply useAll (A := (mem 0 (p+2)).iff (conj (mem 0 (b+2)) (subset 0 (a+2))))
    (Nat.succ_pos _) (upTwo h)
  apply useIff (A := mem 0 (p+1)) (B := conj (mem 0 (b+1)) (subset 0 (a+1)))
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply unpack (List.mem_cons_self ..)
  have denied := upMem no
  have e : (incl x a).neg.lift = (incl (x+1) (a+1)).neg := congrArg F.neg (renameIncl Nat.succ x a)
  rw [e] at denied
  exact included (x := x+1) (q := 0) (a := a+1) (by omega) (by omega)
    (tail (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (tail (tail (tail denied)))

def criterion (a x : Nat) := test a (ZF.ObjectTranslation.atom ZF.Bisimulation.belongs 0 (x+1))

theorem repLaw (a x : Nat) : Aux.law (criterion a x) = rep 0 (a+1) (x+1) := by
  have e : (embed (criterion a x)).rename (ZF.up Nat.succ) =
      conj (mem 0 (a+2)) (belongsAt 0 (x+2)) := by
    change (conj (mem 0 (a+1)) (belongsAt 0 (x+1))).rename _ = _
    rw [rename, renameBelongs]
    rfl
  unfold Aux.law
  rw [e]
  rfl

def backward (ha : a < n) (hb : b < n) (hp : p < n) (hx : x < n)
    (h : screen p b a ∈ Γ) (r : roof b ∈ Γ) (lt : prec a b ∈ Γ)
    (sub : incl x a ∈ Γ) (no : (belongsAt x p).neg ∈ Γ) : Der n m Γ := by
  have sc : (criterion a x).Scoped (n+1) := by
    have ok := ZF.ObjectTranslation.scoped_atom ZF.Bisimulation.belongs_scoped
      (Nat.succ_pos n) (Nat.succ_lt_succ hx)
    simp [criterion, test, ha, ok]
  apply withInsert ha hb sc r lt
  rw [repLaw]
  apply assertMem (i := 0) (j := p+1) (by omega) (by omega)
  · exact admit (q := 0) (p := p+1) (b := b+1) (a := a+1) (x := x+1) (by omega)
      (tail (upTwo h)) (tail (upTwo r)) (tail (List.mem_cons_self ..))
      (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (List.mem_cons_self ..)
  apply denyBelongs (i := x+1) (j := p+1) (u := 0) (by omega)
    (tail (moreDenied no)) (List.mem_cons_self ..)
  exact represents (x := x+1) (a := a+1) (q := 0) (by omega) (by omega) (by omega)
    (tail (tail (List.mem_cons_self ..))) (tail (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (tail (upIncl sub))) (List.mem_cons_self ..)

def powerSet (bad : (embed (ZF.Bisimulation.templates.translate ZF.powerSet)).neg ∈ Γ) :
    Der n m Γ := by
  apply denyAll (A := spec incl 0) bad
  apply withRoof (i := 0) (Nat.succ_pos _)
  have sc : (ZF.Formula.all ((ZF.Formula.mem 0 1).imp (.mem 0 3))).Scoped (n+1+1+1) := by
    simp
  apply withSeparated (Nat.succ_pos _) sc
  simp only [List.map_cons, moveSpec renameIncl]
  apply testSpec renameIncl (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..)))
  apply split (List.mem_cons_self ..)
  · apply denyImp (List.mem_cons_self ..)
    exact forward (x := 0) (p := 1) (b := 2) (a := 3) (by omega)
      (tail (tail (List.mem_cons_self ..))) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply denyImp (List.mem_cons_self ..)
    exact backward (x := 0) (p := 1) (b := 2) (a := 3) (by omega) (by omega)
      (by omega) (by omega) (tail (tail (List.mem_cons_self ..)))
      (tail (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (tail (tail (tail (List.mem_cons_self ..)))) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))

end TimeTravelZF.Aux.Power
