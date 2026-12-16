import TimeTravelZF.SealBirth

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

variable {P : List Site} {test : EntryTest} {N : Nat} {z : Config}
  {w : Frame} {xs : Slots} {C : ZF.Formula}

def rightCall (P : List Site) (N : Nat) (z : Config) (w : Frame) (xs : Slots) :
    Option Config := do
  let v :: _ := w.reps | none
  let [(_, .witness x (.pair _ (.pair yes no)))] := xs | none
  let m := Trigger.back v
  let u ← step N z.board m
  let base := retained N (seed N) (z.history ++ [m]) 0
  let o ← draw N u base 2
  let f := ((v+2) + ·)
  let c ← call N o ((no.send f).send id) (Trigger.sealAt u (f x) v (yes.send f))
  resumeBlock P z [m,.draw base 2] c

theorem readStep {s u : State} {moves : List Move} {m : Move}
    (ok : run N (seed N) moves = some s)
    (play : run N (seed N) (moves ++ [m]) = some u) : step N s m = some u := by
  rw [run_append,ok] at play
  change ((step N s m).bind fun next => some next) = some u at play
  cases h : step N s m <;> rw [h] at play <;> exact play

theorem rightCall_correct (prg : ProgramOK P N) (ok : StateOK P (Trigger.gate N test) N z)
    (control : z.control = .special w xs) (kind : w.kind = .trigger .right C) :
    ExtStep P (Trigger.gate N test) N z (rightCall P N z w xs) := by
  obtain ⟨v,params,e,reps,support,inputs,val⟩ := trigger_input ok control kind
  obtain ⟨x,a,y,d,rfl,hx,edge,arg,denied⟩ := Trigger.right_input val
  obtain ⟨u,play,ret⟩ := support.firstReturn ok.play
  have ready := Trigger.prepareRight support ret (saturated_run ok.play) (saturated_run play)
    hx edge arg denied
  obtain ⟨o,drawn,_,_⟩ := Regularity.ordinary (Regularity.seed_base play) ret.room N 2 (by decide)
  obtain ⟨sealedVal,deny⟩ := ready.make play drawn
  obtain ⟨c,exec,done⟩ := call_correct (drawPlay play drawn) deny sealedVal
  simp only [rightCall,reps,inputs,readStep ok.play play,drawn,bind,Option.bind,exec]
  rw [List.append_assoc] at done
  exact resumeBlock_correct prg ok done

def withSeparation (next : Handler) : Handler := fun P N z =>
  match z.control with
  | .special w xs =>
    match w.kind with
    | .trigger .left _ => leftCall P N z w xs
    | .trigger .right _ => rightCall P N z w xs
    | _ => next P N z
  | _ => next P N z

def afterSeparation : Control → Prop
  | .proof (.regular ..) .. | .proof (.least ..) .. => True
  | .special w _ =>
    match w.kind with
    | .trigger .left _ | .trigger .right _ | .positive => False
    | _ => True
  | _ => False

theorem separation_correct {next : Handler} (prg : ProgramOK P N)
    (h : StateOK P (Trigger.gate N test) N z) (pending : afterInsert z.control)
    (later : afterSeparation z.control → ExtStep P (Trigger.gate N test) N z (next P N z)) :
    ExtStep P (Trigger.gate N test) N z (withSeparation next P N z) := by
  have valid := h.ready
  unfold withSeparation
  generalize eq : z.control = control at valid pending later ⊢
  cases control with
  | proof t Γ w xs pc =>
    cases t <;> simp only [afterInsert] at pending <;> try contradiction
    all_goals exact later True.intro
  | special w xs =>
    simp only [afterSeparation] at later
    dsimp only
    cases kind : w.kind with
    | positive => exact (valid.1 kind).elim
    | regularity | minimum => exact later (by rw [kind]; trivial)
    | trigger t C =>
      cases t with
      | left => exact leftCall_correct prg h eq kind
      | right => exact rightCall_correct prg h eq kind
      | collectAt => exact later (by rw [kind]; trivial)

theorem remaining_after_separation {next : Handler} {d : Tree}
    (prg : ProgramOK (cutTable d) N)
    (last : ∀ z, StateOK (cutTable d) (Trigger.gate N test) N z → afterSeparation z.control →
      ExtStep (cutTable d) (Trigger.gate N test) N z (next (cutTable d) N z)) :
    Remaining (build (withCollection (withInsert (withSeparation next)))) (Trigger.gate N test) d N :=
  remaining_two prg fun z h pending => separation_correct prg h pending (last z h)

end TimeTravelZF.Aux.Replay
