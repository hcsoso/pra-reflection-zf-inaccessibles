import TimeTravelZF.TraceFailure

/-! A least failure cannot be a successor. Choose representatives for
the predecessor and its output, use minimality to obtain the old trace,
then extend it at the two representatives supplied by the failure. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Trace.Op
open F Der Rows
open TimeTravelZF.Aux.Union (tail)

variable {n m x y z r w : Nat} {Γ : Ctx} {p i j : Num} {o : Op}

def extendAt (supply : o.Supply) (hp : width p ≤ m) (hj : width j ≤ m)
    (hx : x < n) (hr : r < n) (hw : w < n) (hy : y < n) (hz : z < n)
    (ih : (o.failure p j x).neg ∈ Γ) (a : represents p x ∈ Γ)
    (prev : represents j r ∈ Γ) (out : represents (o.result p j) w ∈ Γ)
    (b : represents (.succ j) y ∈ Γ) (c : represents (o.update p (o.result p j)) z ∈ Γ)
    (bad : (o.rel.test x y z).neg ∈ Γ) : Der n m Γ := by
  refine cut (o.rel.fits hx hr hw) ?_ (previous hr hw (List.mem_cons_of_mem _ ih)
    (List.mem_cons_of_mem _ a) (List.mem_cons_of_mem _ prev) (List.mem_cons_of_mem _ out)
    (List.mem_cons_self ..))
  refine cut (fitsSucc hy hr) ?_ (fromSucc hj hr hy (tail prev) (tail b) (List.mem_cons_self ..))
  refine cut (o.fitsStep hx hw hz) ?_ (supply hp (o.fitsResult hp hj) hx hw hz
    (List.mem_cons_of_mem _ (tail a)) (List.mem_cons_of_mem _ (tail out))
    (List.mem_cons_of_mem _ (tail c)) (List.mem_cons_self ..))
  exact grow (o := o) hx hr hw hy hz (tail (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (tail bad))

def choosePrevious (supply : o.Supply) (hp : width p ≤ m) (hj : width j ≤ m)
    (hx : x < n) (hy : y < n) (hz : z < n)
    (ih : (o.failure p j x).neg ∈ Γ) (a : represents p x ∈ Γ)
    (b : represents (.succ j) y ∈ Γ) (c : represents (o.update p (o.result p j)) z ∈ Γ)
    (bad : (o.rel.test x y z).neg ∈ Γ) : Der n m Γ := by
  apply chooseRep hj
  apply chooseRep (o.fitsResult hp hj)
  simp only [List.map_cons, liftRep]
  have prior := upMem (upMem ih)
  have deny := upMem (upMem bad)
  simp only [lift, rename, renFailure, Relation.renameTest] at prior deny
  exact extendAt supply hp hj (x := x+2) (r := 1) (w := 0) (y := y+2) (z := z+2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (tail prior)
    (by rw [← liftRep, ← liftRep]; exact tail (upMem (upMem a)))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
    (by rw [← liftRep, ← liftRep]; exact tail (upMem (upMem b)))
    (by rw [← liftRep, ← liftRep]; exact tail (upMem (upMem c))) (tail deny)

def stepCase (supply : o.Supply) (hp : width p ≤ m) (hi : width i ≤ m)
    (hj : width j ≤ m) (hx : x < n) (e : numEq i (.succ j) ∈ Γ)
    (h : o.failure p i x ∈ Γ) (ih : (o.failure p j x).neg ∈ Γ) : Der n m Γ := by
  apply openFailure h
  apply usingLabel hi (j := .succ j) (x := 1) hj (by omega)
    (.hyp (tail (tail (upMem (upMem e))))) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply usingLabel (o.fitsResult hp hi) (o.fitsUpdate hp (o.fitsResult hp hj)) (x := 0) (by omega)
    (o.atSucc p (List.mem_cons_of_mem _ (tail (tail (upMem (upMem e))))))
    (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..)))
  have prior := upMem (upMem ih)
  simp only [lift, rename, renFailure] at prior
  exact choosePrevious supply hp hj (x := x+2) (y := 1) (z := 0)
    (by omega) (by omega) (by omega) (tail (tail (tail prior)))
    (tail (List.mem_cons_self ..)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_self ..) (by simp)

def construct (supply : o.Supply) : o.Construct := by
  intro n m x y z p i Γ hp hi hx hy hz a b c bad
  refine cut (o.fitFailure hp hi hx) ?_ (previous hy hz (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ a) (List.mem_cons_of_mem _ b) (List.mem_cons_of_mem _ c)
    (List.mem_cons_of_mem _ bad))
  let q := subTerm nextVar p
  have hq : width q ≤ m+1 := widthNext p hp
  apply byMinimum (P := o.failure q (.var 0) x)
    (o.fitFailure hq (by simp [width]) hx) hi
  · simp only [q, instN, subFailure, reopenTerm, subTerm, ZF.push_zero]
    exact List.mem_cons_self ..
  · intro Δ e h
    exact baseCase hq (by simp [width]) hx e h
  · intro Δ e h ih
    rw [liftN, subFailure] at h
    rw [subFailure, under_shift] at ih
    exact stepCase supply (widthNext q hq) (by simp [width]) (by simp [width]) hx e h ih

def addition : Construct .plus := construct plusSupply

def multiplication : Construct .times := construct (timesSupply addition)

end TimeTravelZF.Aux.Trace.Op
