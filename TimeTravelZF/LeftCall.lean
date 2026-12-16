import TimeTravelZF.TriggerLeft

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

variable {P : List Site} {test : EntryTest} {N : Nat} {z : Config}
  {w : Frame} {xs : Slots} {C : ZF.Formula} {t : Trigger}

def resumeBlock (P : List Site) (z : Config) (batch : List Move) (c : Resumption) :=
  (dispatch P c).map (singleton z.labels (z.history ++ batch))

theorem resumeBlock_correct {batch : List Move} {c : Resumption}
    (prg : ProgramOK P N) (ok : StateOK P test N z)
    (done : Delivered N (entry P test) z.labels (z.history ++ batch) c) :
    ExtStep P test N z (resumeBlock P z batch c) := by
  have legal := done.legal
  rw [run_append N _ (z.history ++ batch)] at legal
  obtain ⟨s,play,_⟩ := Option.bind_eq_some_iff.mp legal
  refine progressBlock play (Nat.le_trans ok.ticks ?_) (Extends.refl _) (dispatch_progress prg done)
  rw [run_append,ok.play] at play
  have suffix : run N z.board batch = some s := play
  apply Nat.le_of_not_gt
  intro lt
  have hp := (retain_run suffix).page (List.getElem?_eq_getElem lt)
  simp at hp

theorem trigger_input (ok : StateOK P (Trigger.gate N test) N z)
    (control : z.control = .special w xs) (kind : w.kind = .trigger t C) :
    ∃ v params e, w.reps = v :: params ∧
      Trigger.Support N v w.code z.board z.labels C params t ∧
      xs = [(w.expected z.board id,e)] ∧
      Valid N (entry P (Trigger.gate N test)) z.labels z.board
        (onBoard z.board.now (ZF.push v (Trigger.coords params)) [] (Trigger.hole C t)) e := by
  have ready := ok.ready
  rw [control] at ready
  obtain ⟨_,_,c,_,board,rfl,rfl,delivery⟩ := ready
  obtain ⟨v,params,e,reps,_,nums,hole,cert,inputs,val⟩ := Trigger.delivered delivery kind
  rw [board]
  rw [Trigger.expected_input _ reps nums hole] at val
  exact ⟨v,params,e,reps,cert,inputs,val⟩

def leftCall (P : List Site) (N : Nat) (z : Config) (w : Frame) (xs : Slots) :
    Option Config := do
  let v :: _ := w.reps | none
  let [(_, .witness _ (.pair m d))] := xs | none
  let (move,c) ← openCall N z.board v (v+1) m d
  resumeBlock P z [move] c

theorem leftCall_correct (prg : ProgramOK P N) (ok : StateOK P (Trigger.gate N test) N z)
    (control : z.control = .special w xs) (kind : w.kind = .trigger .left C) :
    ExtStep P (Trigger.gate N test) N z (leftCall P N z w xs) := by
  obtain ⟨v,params,e,reps,support,inputs,val⟩ := trigger_input ok control kind
  obtain ⟨i,m,d,rfl,_,mem,denied⟩ := Trigger.left_input val
  obtain ⟨move,c,exec,done⟩ := Trigger.open_left ok.play support mem denied
  simp only [leftCall,reps,inputs,exec,bind,Option.bind]
  exact resumeBlock_correct prg ok done

end TimeTravelZF.Aux.Replay
