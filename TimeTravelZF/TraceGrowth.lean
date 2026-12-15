import TimeTravelZF.TraceStep

/-! A challenge in the enlarged trace is either strictly before the old
endpoint, where the old transition still works, or at that endpoint,
where functionality identifies the value used by the new transition. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Trace
open F Der Rows
open TimeTravelZF.Aux.Union (tail)

structure Run (n : Nat) (Γ : Ctx) (o : Op) (f g p r y z x w : Nat)
    : Prop extends Extension n Γ f g p r y z where
  hx : x < n
  hw : w < n
  last : entry f r w ∈ Γ
  steps : o.steps f x r ∈ Γ
  update : o.step x w z ∈ Γ

variable {n m f g p r y z x w i v : Nat} {Γ : Ctx} {o : Op}

namespace Run

variable (h : Run n Γ o f g p r y z x w)
include h

theorem cons (A : F) : Run n (A :: Γ) o f g p r y z x w :=
  ⟨h.toExtension.cons A,h.hx,h.hw,List.mem_cons_of_mem _ h.last,
    List.mem_cons_of_mem _ h.steps,List.mem_cons_of_mem _ h.update⟩

theorem shift : Run (n+1) (Γ.map lift) o (f+1) (g+1) (p+1) (r+1) (y+1) (z+1) (x+1) (w+1) :=
  ⟨h.toExtension.shift,Nat.succ_lt_succ h.hx,Nat.succ_lt_succ h.hw,
    by unfold entry; rw [← Relation.liftTest]; exact upMem h.last,
    by rw [← Op.renSteps _ Nat.succ]; exact upMem h.steps,
    by rw [← Op.renStep _ Nat.succ]; exact upMem h.update⟩

def boundary (hi : i < n) (hv : v < n) (eq : sameAt i r ∈ Γ) (a : entry f i v ∈ Γ)
    (bad : (o.advance g x i v).neg ∈ Γ) : Der n m Γ := by
  apply Op.giveAdvance h.hy h.hz bad
  · exact changePred hi h.hr h.hy (List.mem_cons_of_mem _ eq)
      (List.mem_cons_of_mem _ h.step) (List.mem_cons_self ..)
  · exact newEntry h.hg h.hp (List.mem_cons_of_mem _ h.adj)
      (List.mem_cons_of_mem _ h.pair) (List.mem_cons_self ..)
  · apply assertSame hv h.hw
    · refine cut (Relation.entry.fits h.hf h.hr hv) ?_ (Relation.entry.moveMiddle
        h.hf hi hv h.hr (List.mem_cons_of_mem _ (tail eq)) (List.mem_cons_of_mem _ (tail a))
        (List.mem_cons_self ..))
      exact terminal h.hr hv h.hw (List.mem_cons_of_mem _ (tail h.old))
        (List.mem_cons_self ..) (List.mem_cons_of_mem _ (tail h.last))
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact Op.changeValue h.hx hv h.hw h.hz (List.mem_cons_self ..)
      (tail h.update) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def advance (hi : i < n) (hv : v < n) (pos : belongsAt i y ∈ Γ) (a : entry g i v ∈ Γ)
    (bad : (o.advance g x i v).neg ∈ Γ) : Der n m Γ := by
  refine cut (Relation.entry.fits h.hf hi hv) ?_ ((h.cons _).toExtension.recover hi hv
    (List.mem_cons_of_mem _ pos) (List.mem_cons_of_mem _ a) (List.mem_cons_self ..))
  apply readSuccessor hi (List.mem_cons_of_mem _ h.step)
  apply useIff (List.mem_cons_self ..) (tail pos)
  apply casesOr (A := belongsAt i r) (B := sameAt i r) (List.mem_cons_self ..)
  · apply Op.readStep hi hv (tail (tail h.steps)) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..)))
    exact Op.copyAdvance h.hg (List.mem_cons_of_mem _ (tail (tail h.adj)))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (tail (tail bad)))
  · exact ((((h.cons _).cons _).cons _).cons _).boundary hi hv (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..))) (tail (tail bad))

def allSteps (bad : (o.steps g x y).neg ∈ Γ) : Der n m Γ := by
  unfold Op.steps at bad
  apply denyAll bad
  apply challenge (List.mem_cons_self ..)
  apply denyImp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [List.map_cons]
  exact (((((h.shift.shift.cons _).cons _).cons _).cons _).cons _).advance
    (i := 1) (v := 0) (by omega) (by omega) (tail (List.mem_cons_self ..))
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def finish (a : o.base f x ∈ Γ) (bad : (o.rel.test x y z).neg ∈ Γ) : Der n m Γ := by
  apply Op.giveTrace (o := o) h.hg bad
  · exact (h.cons _).toExtension.valid (List.mem_cons_self ..)
  · exact Op.copyBase h.hg (List.mem_cons_of_mem _ h.adj)
      (List.mem_cons_of_mem _ a) (List.mem_cons_self ..)
  · exact newEntry h.hg h.hp (List.mem_cons_of_mem _ h.adj)
      (List.mem_cons_of_mem _ h.pair) (List.mem_cons_self ..)
  · exact (h.cons _).allSteps (List.mem_cons_self ..)

end Run

def grow (hx : x < n) (hr : r < n) (hw : w < n) (hy : y < n) (hz : z < n)
    (old : o.rel.test x r w ∈ Γ) (succ : successor y r ∈ Γ) (update : o.step x w z ∈ Γ)
    (bad : (o.rel.test x y z).neg ∈ Γ) : Der n m Γ := by
  rw [Op.expansion] at old
  apply witness old
  unfold Op.body
  apply unpack (List.mem_cons_self ..)
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have step := upMem succ
  rw [liftSuccessor] at step
  apply withExtension (f := 0) (r := r+1) (y := y+1) (z := z+1)
    (by omega) (by omega) (by omega) (by omega) (tail (tail (List.mem_cons_self ..)))
    (List.mem_cons_of_mem _ (tail (tail (tail step))))
  intro Δ ext prior
  have a := prior (o.base 0 (x+1)) (tail (List.mem_cons_self ..))
  have b := prior (entry 0 (r+1) (w+1)) (List.mem_cons_self ..)
  have c := prior (o.steps 0 (x+1) (r+1)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have d := prior _ (List.mem_cons_of_mem _ (tail (tail (tail (upMem update)))))
  have e := prior _ (List.mem_cons_of_mem _ (tail (tail (tail (upMem bad)))))
  simp only [lift, entry, rename, Op.renBase, Op.renSteps, Op.renStep, Relation.renameTest]
    at a b c d e
  have h : Run (n+3) Δ o 2 0 1 (r+3) (y+3) (z+3) (x+3) (w+3) :=
    ⟨ext,by omega,by omega,b,c,d⟩
  exact h.finish a e

end TimeTravelZF.Aux.Trace
