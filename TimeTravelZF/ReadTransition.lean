import TimeTravelZF.LocatedEntry

/-! Read the first entry and a single transition. The multiplication
transition uses the extraction direction for addition. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Trace.Op
open F Der Rows
open TimeTravelZF.Aux.Union (tail)

variable {n m f x y z r w : Nat} {Γ : Ctx} {p i j k q : Num} {o : Op}

def Extract (o : Op) := ∀ {n m x y z : Nat} {p j : Num} {Γ : Ctx},
    width p ≤ m → width j ≤ m → x < n → y < n → z < n →
    represents p x ∈ Γ → represents j y ∈ Γ → o.rel.test x y z ∈ Γ →
    (represents (o.result p j) z).neg ∈ Γ → Der n m Γ

def ReadUpdate (o : Op) := ∀ {n m x w z : Nat} {p q : Num} {Γ : Ctx},
    width p ≤ m → width q ≤ m → x < n → w < n → z < n →
    represents p x ∈ Γ → represents q w ∈ Γ → o.step x w z ∈ Γ →
    (represents (o.update p q) z).neg ∈ Γ → Der n m Γ

def plusUpdate : ReadUpdate .plus := by
  intro n m x w z p q Γ _ hq _ hw hz _ b a bad
  exact toSucc hq hw hz b a bad

def timesUpdate (add : Extract .plus) : ReadUpdate .times := by
  intro n m x w z p q Γ hp hq hx hw hz a b s bad
  exact add hq hp hw hx hz b a s bad

def readStart (hx : x < n) (hz : z < n) (arg : represents p x ∈ Γ)
    (a : o.start x z ∈ Γ) (bad : (represents (o.origin p) z).neg ∈ Γ) : Der n m Γ := by
  cases o
  · exact readVariable hz hx arg a bad
  · exact toZero hz a bad

def firstLocated (hp : width p ≤ m) (hi : width i ≤ m) (hx : x < n)
    (e : numEq i .zero ∈ Γ) (arg : represents p x ∈ Γ) (a : o.base f x ∈ Γ)
    (bad : (located f i (o.result p i)).neg ∈ Γ) : Der n m Γ := by
  unfold base at a
  apply openThree a
  have deny := upMem (upMem bad)
  have l := upMem (upMem arg)
  simp only [lift, rename, renLocated, renameRep] at deny l
  apply locate (r := 1) (w := 0) (f := f+2) (by omega) (by omega)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_of_mem _ (tail deny))
  · refine cut (fitRep (i := .zero) (x := 1) (Nat.zero_le _) (by omega)) ?_
      (toZero (x := 1) (by omega) (tail (List.mem_cons_self ..)) (List.mem_cons_self ..))
    exact relabel (i := .zero) (Nat.zero_le _) hi
      (.symm (.hyp (List.mem_cons_of_mem _ (tail (tail (upMem (upMem e)))))))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · refine cut (fitRep (o.fitsOrigin hp) (x := 0) (by omega)) ?_
      (readStart (o := o) (x := x+2) (z := 0) (by omega) (by omega)
        (List.mem_cons_of_mem _ (tail (tail l))) (tail (tail (List.mem_cons_self ..)))
        (List.mem_cons_self ..))
    exact relabel (o.fitsOrigin hp) (o.fitsResult hp hi)
      (o.atZero p (List.mem_cons_of_mem _ (tail (tail (upMem (upMem e)))))).symm
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def nextLocated (read : o.ReadUpdate) (hp : width p ≤ m) (hi : width i ≤ m)
    (hk : width k ≤ m) (hx : x < n) (hr : r < n) (hw : w < n)
    (e : numEq i (.succ k) ∈ Γ) (arg : represents p x ∈ Γ)
    (idx : represents k r ∈ Γ) (val : represents (o.result p k) w ∈ Γ)
    (a : o.advance f x r w ∈ Γ) (bad : (located f i (o.result p i)).neg ∈ Γ) :
    Der n m Γ := by
  unfold advance at a
  apply openThree a
  have deny := upMem (upMem bad)
  have l := upMem (upMem arg)
  have b := upMem (upMem idx)
  have c := upMem (upMem val)
  simp only [lift, rename, renLocated, renameRep] at deny l b c
  apply locate (r := 1) (w := 0) (f := f+2) (by omega) (by omega)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_of_mem _ (tail deny))
  · refine cut (fitRep (i := .succ k) (x := 1) hk (by omega)) ?_
      (toSucc hk (x := r+2) (y := 1) (by omega) (by omega)
        (List.mem_cons_of_mem _ (tail (tail b))) (tail (List.mem_cons_self ..)) (List.mem_cons_self ..))
    exact relabel (i := .succ k) hk hi
      (.symm (.hyp (List.mem_cons_of_mem _ (tail (tail (upMem (upMem e)))))))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · have hu := o.fitsUpdate hp (o.fitsResult hp hk)
    refine cut (fitRep hu (x := 0) (by omega)) ?_
      (read hp (o.fitsResult hp hk) (x := x+2) (w := w+2) (z := 0) (by omega) (by omega)
        (by omega) (List.mem_cons_of_mem _ (tail (tail l))) (List.mem_cons_of_mem _ (tail (tail c)))
        (tail (tail (List.mem_cons_self ..))) (List.mem_cons_self ..))
    exact relabel hu (o.fitsResult hp hi)
      (o.atSucc p (List.mem_cons_of_mem _ (tail (tail (upMem (upMem e)))))).symm
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

end TimeTravelZF.Aux.Trace.Op
