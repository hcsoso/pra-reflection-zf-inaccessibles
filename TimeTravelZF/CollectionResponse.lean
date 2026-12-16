import TimeTravelZF.CollectionHit

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

variable {P : List Site} {test : EntryTest} {N a : Nat} {z : Config}
  {w : Frame} {xs : Slots} {C : ZF.Formula}

def collectionResponse (P : List Site) (N : Nat) (z : Config) (w : Frame) (xs : Slots) :
    Option Config := do
  let q :: _ := w.reps | none
  let [(_, .witness _ (.pair _ (.pair (.witness y arg) no)))] := xs | none
  let first := Trigger.back q
  let s ← step N z.board first
  let base := retained N (seed N) (z.history ++ [first]) 0
  let u ← draw N s base 2
  let last := Trigger.cross s q
  let o ← step N u last
  let f := ((q+2) + ·)
  let c ← call N o ((no.send f).send (Trigger.offset s))
    (Trigger.collected s (f y) q (arg.send f))
  resumeBlock P z [first,.draw base 2,last] c

theorem collectionResponse_correct (prg : ProgramOK P N) (ok : StateOK P (Trigger.gate N test) N z)
    (control : z.control = .special w xs) (kind : w.kind = .trigger (.collectAt a) C) :
    ExtStep P (Trigger.gate N test) N z (collectionResponse P N z w xs) := by
  obtain ⟨q,params,e,reps,support,inputs,val⟩ := trigger_input ok control kind
  obtain ⟨x,y,m,arg,no,rfl,hx,hy,mem,yes,deny⟩ := Trigger.collection_input val
  obtain ⟨s,play,ret⟩ := support.firstReturn ok.play
  have ready := Trigger.prepareCollect support ret (saturated_run ok.play) (saturated_run play)
    hx hy mem yes deny
  obtain ⟨u,drawn,_,_⟩ := Regularity.ordinary (Regularity.seed_base play) ret.room N 2 (by decide)
  obtain ⟨o,legal,crossed⟩ := ready.crossing play drawn
  obtain ⟨c,exec,done⟩ := ready.finish (saturated_run play) legal crossed
  simp only [collectionResponse,reps,inputs,readStep ok.play play,drawn,
    readStep (drawPlay play drawn) legal,bind,Option.bind,exec]
  simp only [List.append_assoc] at done
  exact resumeBlock_correct prg ok done

def withResponse (next : Handler) : Handler := fun P N z =>
  match z.control with
  | .special w xs =>
    match w.kind with
    | .trigger (.collectAt _) _ => collectionResponse P N z w xs
    | _ => next P N z
  | _ => next P N z

def inductionOnly : Control → Prop
  | .proof (.regular ..) .. | .proof (.least ..) .. => True
  | .special w _ => w.kind = .regularity ∨ w.kind = .minimum
  | _ => False

theorem response_correct {next : Handler} (prg : ProgramOK P N)
    (h : StateOK P (Trigger.gate N test) N z) (pending : afterSeparation z.control)
    (later : inductionOnly z.control → ExtStep P (Trigger.gate N test) N z (next P N z)) :
    ExtStep P (Trigger.gate N test) N z (withResponse next P N z) := by
  unfold withResponse
  generalize eq : z.control = control at pending later ⊢
  cases control with
  | proof t Γ w xs pc =>
    cases t <;> simp only [afterSeparation] at pending <;> try contradiction
    all_goals exact later True.intro
  | special w xs =>
    simp only [afterSeparation] at pending
    dsimp only
    cases kind : w.kind with
    | positive => rw [kind] at pending; contradiction
    | regularity => exact later (.inl kind)
    | minimum => exact later (.inr kind)
    | trigger t C =>
      rw [kind] at pending
      cases t with
      | left | right => contradiction
      | collectAt => exact collectionResponse_correct prg h eq kind

def withTriggers (next : Handler) :=
  build (withCollection (withInsert (withSeparation (withResponse next))))

theorem remaining_induction {next : Handler} {d : Tree}
    (prg : ProgramOK (cutTable d) N)
    (last : ∀ z, StateOK (cutTable d) (Trigger.gate N test) N z → inductionOnly z.control →
      ExtStep (cutTable d) (Trigger.gate N test) N z (next (cutTable d) N z)) :
    Remaining (withTriggers next) (Trigger.gate N test) d N :=
  remaining_after_separation prg fun z h pending => response_correct prg h pending (last z h)

end TimeTravelZF.Aux.Replay
