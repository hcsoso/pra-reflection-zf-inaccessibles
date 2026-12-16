import TimeTravelZF.MinimumChoice

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Least
open Game

variable {P : List Site} {N pc : Nat} {z : Config} {w : Frame} {Γ : Ctx}
    {A : F} {xs : Slots} {t : Num}

def start (P : List Site) (N : Nat) (z : Config) (Γ : Ctx) (w : Frame)
    (xs : Slots) (A : F) (t : Num) : Option Config := do
  let (_,p) ← xs[slot (A.instN t) Γ]?
  let (_,d) ← xs[slot (leastNumber A).neg Γ]?
  let k := t.eval w.nums
  let x := retained N (seed N) z.history 0
  let u ← draw N z.board x (k+2)
  let deps := stack N (Minimum.start N z.board x k) w A d (k+1)
  let c ← select N u deps k (p.send id)
  resumeBlock P z [.draw x (k+2)] c

theorem start_correct (prg : ProgramOK P N) (ok : StateOK P (tests N) N z)
    (h : Active P (tests N) N z.labels z.board (.least A t) Γ w xs pc) :
    ExtStep P (tests N) N z (start P N z Γ w xs A t) := by
  have checked := h.checked
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff,decide_eq_true_eq] at checked
  have fit : Fits z.board w A := ⟨checked.1.1.1,h.fit.1⟩
  obtain ⟨p,readP,yes⟩ := slotEvidence h.typed h.valid checked.1.2
  obtain ⟨d,readD,deny⟩ := slotEvidence h.typed h.valid checked.2
  let k := t.eval w.nums
  have room := h.room
  obtain ⟨u,drawn,_,_⟩ := Regularity.ordinary (Regularity.seed_base ok.play) (by omega)
    N (k+2) (by omega)
  have play := drawPlay ok.play drawn
  obtain ⟨typed,valid⟩ := stack_correct ok.play drawn fit deny (Nat.le_refl _)
  have last := Minimum.draw_eq drawn
  change u = layer N (Minimum.start N z.board _ k) (k+1) at last
  rw [← last] at typed valid
  have inst : Valid N (check P N) z.labels z.board (instanceAt z.board w A k) p := by
    unfold onBoard at yes
    rw [actual_instN] at yes
    exact yes
  have pass := Passage.of_draw drawn (instanceAt z.board w A k).grade
  have arg := inst.transport pass (saturated_run ok.play) (saturated_run play)
    (Extends.refl _) (Nat.le_refl _)
  unfold instanceAt at arg
  rw [send_onBoard pass.toGraded (saturated_run ok.play) (saturated_run play) _ _ _ fit.bound] at arg
  obtain ⟨c,exec,done⟩ := select_correct play typed valid (Nat.lt_succ_self k) arg
  unfold k at drawn exec
  simp only [start,readP,readD,bind,Option.bind,drawn,exec]
  exact resumeBlock_correct prg ok done

def again (P : List Site) (N : Nat) (z : Config) (xs : Slots) : Option Config := do
  let c ← respond N z.board xs
  resumeBlock P z [] c

theorem again_correct (prg : ProgramOK P N) (ok : StateOK P (tests N) N z)
    (control : z.control = .special w xs) (kind : w.kind = .minimum) :
    ExtStep P (tests N) N z (again P N z xs) := by
  have ready := ok.ready
  rw [control] at ready
  obtain ⟨_,_,c,hist,board,rfl,rfl,delivery⟩ := ready
  obtain ⟨r,exec,done⟩ := respond_correct delivery kind
  rw [← board] at exec
  rw [← hist] at done
  simp only [again,exec,bind,Option.bind]
  apply resumeBlock_correct prg ok
  rw [List.append_nil]
  exact done

def handle : Handler := fun P N z =>
  match z.control with
  | .proof (.least A t) Γ w xs _ => start P N z Γ w xs A t
  | .special _ xs => again P N z xs
  | _ => none

theorem handle_correct (prg : ProgramOK P N) (ok : StateOK P (tests N) N z)
    (pending : Reg.minimumOnly z.control) :
    ExtStep P (tests N) N z (handle P N z) := by
  have valid := ok.ready
  unfold handle
  generalize eq : z.control = control at valid pending ⊢
  cases control with
  | special => exact again_correct prg ok eq pending
  | proof t Γ w xs pc =>
    obtain ⟨_,active⟩ := valid
    cases t <;> simp only [Reg.minimumOnly] at pending <;> try contradiction
    exact start_correct prg ok active

end TimeTravelZF.Aux.Replay.Least
