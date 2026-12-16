import TimeTravelZF.RegularReturn

/-! The first offer and a later challenge use the very same executable
instruction. The former starts clear. The latter must descend. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Reg
open Game

variable {P : List Site} {next : EntryTest} {N a x pc : Nat} {z : Config}
    {w : Frame} {xs : Slots} {Γ : Ctx}

def start (P : List Site) (N : Nat) (z : Config) (Γ : Ctx) (w : Frame)
    (xs : Slots) (x a : Nat) : Option Config := do
  let (_,m) ← xs[slot (.mem x a) Γ]?
  let (_,d) ← xs[slot (minimal a).neg Γ]?
  attempt P N z (w.rep a) (w.rep x) d m

theorem start_correct (prg : ProgramOK P N)
    (ok : StateOK P (Trigger.gate N (gate N next)) N z)
    (h : Active P (Trigger.gate N (gate N next)) N z.labels z.board (.regular x a) Γ w xs pc) :
    ExtStep P (Trigger.gate N (gate N next)) N z (start P N z Γ w xs x a) := by
  have checked := h.checked
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at checked
  obtain ⟨m,read,mem⟩ := slotEvidence h.typed h.valid checked.1.2
  obtain ⟨d,readD,deny⟩ := slotEvidence h.typed h.valid checked.2
  have ha := h.fit.bound checked.1.2 a (by simp [F.obj]; omega)
  have hx := h.fit.bound checked.1.2 x (by simp [F.obj]; omega)
  have room := h.room
  simp only [start,read,readD,bind,Option.bind]
  exact attempt_correct prg ok ⟨ha,hx,deny,mem⟩ (by omega) (by rw [Regularity.Allowed,h.clear]; rfl)

def again (P : List Site) (N : Nat) (z : Config) (w : Frame) (xs : Slots) :
    Option Config := do
  let [a,_] := w.reps | none
  let [(_, .witness y (.pair m _)),(_,d),_] := xs | none
  attempt P N z a y d m

theorem again_correct (prg : ProgramOK P N)
    (ok : StateOK P (Trigger.gate N (gate N next)) N z)
    (control : z.control = .special w xs) (kind : w.kind = .regularity) :
    ExtStep P (Trigger.gate N (gate N next)) N z (again P N z w xs) := by
  have ready := ok.ready
  rw [control] at ready
  obtain ⟨_,_,c,_,board,rfl,rfl,delivery⟩ := ready
  obtain ⟨a,x,d,m,e,reps,inputs,pos,pin,h,val⟩ := restored delivery kind
  obtain ⟨y,l,r,rfl,cand,allowed⟩ := lower h (saturated_run delivery.legal) pin val
  simp only [again,reps,inputs,stash]
  rw [← board] at pos cand allowed
  exact attempt_correct prg ok cand pos allowed

def handle (rest : Handler) : Handler := fun P N z =>
  match z.control with
  | .proof (.regular x a) Γ w xs _ => start P N z Γ w xs x a
  | .special w xs => if w.kind = .regularity then again P N z w xs else rest P N z
  | _ => rest P N z

def minimumOnly : Control → Prop
  | .proof (.least ..) .. => True
  | .special w _ => w.kind = .minimum
  | _ => False

theorem handle_correct {rest : Handler} (prg : ProgramOK P N)
    (ok : StateOK P (Trigger.gate N (gate N next)) N z) (pending : inductionOnly z.control)
    (later : minimumOnly z.control → ExtStep P (Trigger.gate N (gate N next)) N z (rest P N z)) :
    ExtStep P (Trigger.gate N (gate N next)) N z (handle rest P N z) := by
  have valid := ok.ready
  unfold handle
  generalize eq : z.control = control at valid pending later ⊢
  cases control with
  | proof t Γ w xs pc =>
    obtain ⟨_,active⟩ := valid
    cases t <;> simp only [inductionOnly] at pending <;> try contradiction
    case regular => exact start_correct prg ok active
    case least => exact later True.intro
  | special w xs =>
    dsimp only
    rcases pending with kind | kind
    · simp only [kind,ite_true]
      exact again_correct prg ok eq kind
    · simp only [kind,reduceCtorEq,ite_false]
      exact later kind

theorem remaining_minimum {rest : Handler} {d : Tree}
    (prg : ProgramOK (cutTable d) N)
    (last : ∀ z, StateOK (cutTable d) (Trigger.gate N (gate N next)) N z → minimumOnly z.control →
      ExtStep (cutTable d) (Trigger.gate N (gate N next)) N z (rest (cutTable d) N z)) :
    Remaining (withTriggers (handle rest)) (Trigger.gate N (gate N next)) d N :=
  remaining_induction prg fun z h pending => handle_correct prg h pending (last z h)

end TimeTravelZF.Aux.Replay.Reg
