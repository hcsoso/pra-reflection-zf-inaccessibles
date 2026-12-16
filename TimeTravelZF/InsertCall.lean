import TimeTravelZF.InsertBirth

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

def makeInsert (P : List Site) (N : Nat) (z : Config) (Γ : Ctx) (w : Frame)
    (xs : Slots) (i b : Nat) (C : ZF.Formula) : Option Config := do
  let x := w.rep i
  let s ← draw N z.board x 2
  let M := Trigger.labels z.board z.labels C w.reps
  let first := z.history ++ [.draw x 2]
  let y := retained N (seed N) first 0
  let u ← draw N s y 2
  let second := first ++ [.draw y 2]
  let a := retained N (seed N) second 0
  let o ← draw N u a 2
  let p := z.board.now.dots.length+1
  let k := z.board.archive.length+1
  let l := denial N s y (Trigger.frame w p C .left (.trigger .left C) k []) []
  let r := denial N u a (Trigger.frame w p C .right (.trigger .right C) k []) []
  finish P N o M (second ++ [.draw a 2]) Γ xs (insertAt i b C)
    (.witness p (.pair .atom (.pair .atom (.pair (l.send id) r))))

variable {P : List Site} {test : EntryTest} {N pc i b : Nat} {z : Config}
    {w : Frame} {xs : Slots} {Γ : Ctx} {C : ZF.Formula}

theorem makeInsert_correct (prg : ProgramOK P N)
    (ok : run N (seed N) z.history = some z.board)
    (ticks : z.labels.length ≤ z.board.archive.length)
    (h : Active P (Trigger.gate N test) N z.labels z.board (.insertFailures i b C) Γ w xs pc) :
    ExtStep P (Trigger.gate N test) N z (makeInsert P N z Γ w xs i b C) := by
  have check := h.checked
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff,decide_eq_true_eq] at check
  obtain ⟨_,_,roof⟩ := slotEvidence h.typed h.valid check.1.1.2
  obtain ⟨_,_,path⟩ := slotEvidence h.typed h.valid check.1.2
  have hi := h.fit.bound check.1.2 i (by simp [F.obj]; omega)
  have hb := h.fit.bound check.1.2 b (by simp [F.obj]; omega)
  obtain ⟨j,top,eq,edge⟩ := Trigger.ceiling (y := w.rep b) (saturated_run ok) hi roof path
  have room : 5 ≤ z.board.now.budget := h.room
  obtain ⟨s,drawn,ct,_⟩ := Regularity.ordinary (Regularity.base_of_below ok edge)
    (by omega) N 2 (by decide)
  have first := drawPlay ok drawn
  obtain ⟨lo,up⟩ := Trigger.between hi hb (saturated_run ok) top eq edge drawn (saturated_run first)
  have paid := h.insertCredit ok
  obtain ⟨len,left,right⟩ := Trigger.two drawn ticks h.fit.1 paid check.1.1.1 (by omega)
  obtain ⟨wl,wr⟩ := Trigger.insertWidths h.fit check.2
  let p := z.board.now.dots.length+1
  let k := z.board.archive.length+1
  have early : ∀ j, j < z.board.now.dots.length → j < p := fun _ h => Nat.lt_succ_of_lt h
  have live := (List.getElem?_eq_some_iff.mp left.last).choose
  have rl := Trigger.prepare (u := s) h.fit wl early live (.trigger .left C) k []
  obtain ⟨u,second,play,ct',_,l⟩ :=
    Trigger.save first (Regularity.seed_base first) (by omega) paid rl
      (left.accept (P := P) (next := test) (caps_run first) _)
  have maps := Passage.of_draw second
  have live' := (maps 0).toGraded.valid live
  have right' := right.carry (maps N) (caps_run play).1 (Extends.refl _)
  have rr := Trigger.prepare (u := u) h.fit wr early live' (.trigger .right C) k []
  obtain ⟨o,third,played,_,_,r⟩ :=
    Trigger.save play (Regularity.seed_base play) (by omega) paid rr
      (right'.accept (P := P) (next := test) (caps_run play) _)
  have rl' := Trigger.prepare (u := u) h.fit wl early live' (.trigger .left C) k []
  have l' := Trigger.keep l rl' (saturated_run play) (saturated_run played) (Passage.of_draw third)
  have tail (n : Nat) : Passage s o id n := by
    have m := (maps n).comp (Passage.of_draw third n)
    rw [Nat.min_self] at m
    exact m
  have pass (n : Nat) : Passage z.board o id n := by
    have m := (Passage.of_draw drawn n).comp (tail n)
    rw [Nat.min_self] at m
    exact m
  have hsi := (Passage.of_draw drawn 0).toGraded.valid hi
  have hsb := (Passage.of_draw drawn 0).toGraded.valid hb
  have value := Trigger.insertValue (i := i) (b := b) ((pass 0).toGraded.valid hi)
    ((tail 0).toGraded.valid live) ((pass 0).toGraded.valid hb)
    ((tail 0).below hsi live lo) ((tail 0).below live hsb up) l' r
  simp only [makeInsert,bind,drawn,Option.bind,second,third]
  simp only [List.append_assoc] at played ⊢
  exact finish_correct prg ok h check.2 played pass (Nat.le_trans len (archive_le (tail 0)))
    (stamp_ext _ _ _) value

def withInsert (next : Handler) : Handler := fun P N z =>
  match z.control with
  | .proof (.insertFailures i b C) Γ w xs _ => makeInsert P N z Γ w xs i b C
  | _ => next P N z

def afterInsert : Control → Prop
  | .proof (.regular ..) .. | .proof (.least ..) .. | .special .. => True
  | _ => False

theorem insert_correct {next : Handler} (prg : ProgramOK P N)
    (h : StateOK P (Trigger.gate N test) N z) (pending : afterCollection z.control)
    (later : afterInsert z.control → ExtStep P (Trigger.gate N test) N z (next P N z)) :
    ExtStep P (Trigger.gate N test) N z (withInsert next P N z) := by
  have valid := h.ready
  unfold withInsert
  generalize eq : z.control = control at valid pending later ⊢
  cases control with
  | special => exact later True.intro
  | proof t Γ w xs pc =>
    obtain ⟨_,active⟩ := valid
    cases t <;> simp only [afterCollection] at pending <;> try contradiction
    case insertFailures => exact makeInsert_correct prg h.play h.ticks active
    all_goals exact later True.intro

theorem remaining_two {next : Handler} {d : Tree}
    (prg : ProgramOK (cutTable d) N)
    (last : ∀ z, StateOK (cutTable d) (Trigger.gate N test) N z → afterInsert z.control →
      ExtStep (cutTable d) (Trigger.gate N test) N z (next (cutTable d) N z)) :
    Remaining (build (withCollection (withInsert next))) (Trigger.gate N test) d N :=
  remaining_three prg fun z h pending => insert_correct prg h pending (last z h)

end TimeTravelZF.Aux.Replay
