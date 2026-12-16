import TimeTravelZF.DrawCall
import TimeTravelZF.ReplayStages

/-! A requested numeral n determines one draw of size n+1. Its final
insert, supported by the earlier n inserts, answers the bank request. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

variable {P : List Site} {test : EntryTest} {N pc : Nat} {z : Config}
    {w : Frame} {xs : Slots} {Γ : Ctx} {b : Nat} {q : Num}

theorem bankSlots {s : State} {e : Evidence} {L : Ledger} {check : EntryTest} {a : Ref}
    (h : Valid N check L s (.bank a) e) :
    ∃ x y i, a = pt s i ∧ e = .slots [x,y,i] ∧ BankAt L s x y i := by
  cases h with
  | bank cert => exact ⟨_,_,_,rfl,rfl,cert⟩

def makeSupply (P : List Site) (N : Nat) (z : Config) (Γ : Ctx) (w : Frame)
    (xs : Slots) (b : Nat) (q : Num) : Option Config := do
  let (_, .slots [x,_,i]) ← xs[slot (.bank b) Γ]? | none
  let n := q.eval w.nums
  let u ← draw N z.board x (n+1)
  let M := rowLabels z.labels z.board.archive.length n
  let top := z.board.now.dots.length+n
  let row := top :: trail z.board.now.dots.length n
  finish P N u M (z.history ++ [.draw x (n+1)]) Γ xs (supply q b)
    (.witness top (.pair (.slots (i :: row)) (.slots row)))

theorem makeSupply_correct (prg : ProgramOK P N)
    (ok : run N (seed N) z.history = some z.board)
    (ticks : z.labels.length ≤ z.board.archive.length)
    (h : Active P test N z.labels z.board (.bankSupply b q) Γ w xs pc) :
    ExtStep P test N z (makeSupply P N z Γ w xs b q) := by
  have check := h.checked
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at check
  obtain ⟨e,read,value⟩ := slotEvidence h.typed h.valid check.1.2
  obtain ⟨x,y,i,eq,rfl,bank⟩ := bankSlots (a := atRef z.board w b) value
  have room : 5 ≤ z.board.now.budget := h.room
  let n := q.eval w.nums
  obtain ⟨u,drawn,_,_⟩ := Regularity.ordinary (Regularity.base_of_below ok bank.lower)
    (by omega) N (n+1) (by omega)
  obtain ⟨len,chain,lower,live⟩ := rowsDraw ticks drawn bank
  have play := drawPlay ok drawn
  have sat := saturated_run play
  have pass := Passage.of_draw drawn 0
  have target : atRef u w b = pt u i := by
    have hi := h.fit.bound check.1.2 b (by simp [F.obj])
    exact congrArg Ref.point (point_eq sat
      (pass.same hi bank.tag.bound (pt_same (saturated_run ok) hi bank.tag.bound eq)))
  have edge : u.now.below (z.board.now.dots.length+n) i = true := by
    have upper := live.upper
    obtain ⟨_,_,g⟩ := sat
    simp only [Board.below,g,List.contains_iff_mem] at lower upper ⊢
    exact GraphFacts.down_trans lower upper
  unfold n at drawn
  simp only [makeSupply,read,bind,Option.bind,drawn]
  apply finish_correct prg ok h check.2 play (Passage.of_draw drawn) len (rows_extend _ _ _)
  apply supplyValue chain.tag.bound _ (.row chain)
  rw [target]
  exact .member chain.tag.bound live.tag.bound edge (.bank live.tag chain)

/-- All the ordinary draw-and-call leaves. -/
def build (next : Handler) : Handler := fun P N z =>
  match z.control with
  | .proof (.commonRoof i j) Γ _ xs _ => makeCommon P N z Γ xs i j
  | .proof .bankExists Γ _ xs _ => makeBank P N z Γ xs
  | .proof (.bankSupply b q) Γ w xs _ => makeSupply P N z Γ w xs b q
  | _ => next P N z

def unresolved : Control → Prop
  | .proof (.insertFailures ..) .. | .proof (.collection ..) ..
  | .proof (.regular ..) .. | .proof (.least ..) .. | .special .. => True
  | _ => False

theorem build_correct {next : Handler} (prg : ProgramOK P N) (h : StateOK P test N z)
    (pending : deferred z.control = true)
    (later : unresolved z.control → ExtStep P test N z (next P N z)) :
    ExtStep P test N z (build next P N z) := by
  have ok := h.play
  have ticks := h.ticks
  have valid := h.ready
  unfold build
  generalize eq : z.control = control at valid pending later ⊢
  cases control with
  | special => exact later True.intro
  | proof t Γ w xs pc =>
    obtain ⟨_,active⟩ := valid
    cases t <;> simp only [deferred,route] at pending <;> try contradiction
    case commonRoof => exact makeCommon_correct prg ok ticks active
    case bankExists => exact makeBank_correct prg ok ticks active
    case bankSupply => exact makeSupply_correct prg ok ticks active
    all_goals exact later True.intro

theorem remaining_four {next : Handler} {d : Tree}
    (prg : ProgramOK (cutTable d) N)
    (last : ∀ z, StateOK (cutTable d) test N z → unresolved z.control →
      ExtStep (cutTable d) test N z (next (cutTable d) N z)) :
    Remaining (build next) test d N :=
  fun z h pending => build_correct prg h pending (last z h)

end TimeTravelZF.Aux.Replay
