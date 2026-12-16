import TimeTravelZF.TriggerBirth

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

def makeCollection (P : List Site) (N : Nat) (z : Config) (Γ : Ctx) (w : Frame)
    (xs : Slots) (a : Nat) (C : ZF.Formula) : Option Config := do
  let x := retained N (seed N) z.history 0
  let s ← draw N z.board x 4
  let first := z.history ++ [.draw x 4]
  let y := retained N (seed N) first 0
  let u ← draw N s y 2
  let q := z.board.now.dots.length+5
  let k := z.board.archive.length+5
  let f := Trigger.frame w q C (.collectAt a) (.trigger (.collectAt a) C) k []
  finish P N u z.labels (first ++ [.draw y 2]) Γ xs (collect a C)
    (.witness q (denial N s y f []))

variable {P : List Site} {test : EntryTest} {N pc a : Nat} {z : Config}
    {w : Frame} {xs : Slots} {Γ : Ctx} {C : ZF.Formula}

theorem makeCollection_correct (prg : ProgramOK P N)
    (ok : run N (seed N) z.history = some z.board)
    (ticks : z.labels.length ≤ z.board.archive.length)
    (h : Active P (Trigger.gate N test) N z.labels z.board (.collection a C) Γ w xs pc) :
    ExtStep P (Trigger.gate N test) N z (makeCollection P N z Γ w xs a C) := by
  have check := h.checked
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff,decide_eq_true_eq] at check
  have room : 5 ≤ z.board.now.budget := h.room
  obtain ⟨s,drawn,ct,_⟩ := Regularity.ordinary (Regularity.seed_base ok) (by omega) N 4 (by decide)
  have play := drawPlay ok drawn
  have paid := h.collectCredit ok
  have cert := Trigger.collectionDraw (L := z.labels) drawn check.1.1 h.fit.1 paid check.1.2 (by omega)
  let q := z.board.now.dots.length+5
  let k := z.board.archive.length+5
  have live := (List.getElem?_eq_some_iff.mp cert.last).choose
  have ready := Trigger.prepare h.fit (Trigger.collectWidth h.fit check.2)
    (v := q) (u := s) (fun i hi => Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)) live
    (.trigger (.collectAt a) C) k []
  obtain ⟨u,second,played,_,_,arg⟩ :=
    Trigger.save play (Regularity.seed_base play) (by omega) paid ready
      (cert.accept (P := P) (next := test) (caps_run play) _)
  have pass (r : Nat) : Passage z.board u id r := by
    have both := (Passage.of_draw drawn r).comp (Passage.of_draw second r)
    rw [Nat.min_self] at both
    exact both
  have len := Nat.le_trans ticks (archive_le (pass 0))
  have value := Trigger.collectValue ((Passage.of_draw second 0).toGraded.valid live) arg
  simp only [makeCollection,bind,drawn,Option.bind,second]
  rw [List.append_assoc] at played ⊢
  exact finish_correct prg ok h check.2 played pass len (Extends.refl _) value

def withCollection (next : Handler) : Handler := fun P N z =>
  match z.control with
  | .proof (.collection a C) Γ w xs _ => makeCollection P N z Γ w xs a C
  | _ => next P N z

def afterCollection : Control → Prop
  | .proof (.insertFailures ..) .. | .proof (.regular ..) .. | .proof (.least ..) ..
  | .special .. => True
  | _ => False

theorem collection_correct {next : Handler} (prg : ProgramOK P N)
    (h : StateOK P (Trigger.gate N test) N z) (pending : unresolved z.control)
    (later : afterCollection z.control → ExtStep P (Trigger.gate N test) N z (next P N z)) :
    ExtStep P (Trigger.gate N test) N z (withCollection next P N z) := by
  have valid := h.ready
  unfold withCollection
  generalize eq : z.control = control at valid pending later ⊢
  cases control with
  | special => exact later True.intro
  | proof t Γ w xs pc =>
    obtain ⟨_,active⟩ := valid
    cases t <;> simp only [unresolved] at pending <;> try contradiction
    case collection => exact makeCollection_correct prg h.play h.ticks active
    all_goals exact later True.intro

theorem remaining_three {next : Handler} {d : Tree}
    (prg : ProgramOK (cutTable d) N)
    (last : ∀ z, StateOK (cutTable d) (Trigger.gate N test) N z → afterCollection z.control →
      ExtStep (cutTable d) (Trigger.gate N test) N z (next (cutTable d) N z)) :
    Remaining (build (withCollection next)) (Trigger.gate N test) d N :=
  remaining_four prg fun z h pending => collection_correct prg h pending (last z h)

end TimeTravelZF.Aux.Replay
