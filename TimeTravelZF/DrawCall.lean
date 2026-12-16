import TimeTravelZF.FreshBank

/-! Finish a block of ordinary draws by calling the original denial.
The last move is the call itself, so a special entry sees exactly the
controls it was given, including when a refill would be illegal. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

variable {P : List Site} {test : EntryTest} {N pc : Nat} {z : Config}
    {s u : State} {L M : Ledger} {moves batch : List Move}
    {w : Frame} {xs : Slots} {Γ : Ctx} {A : F} {t : Tree} {e : Evidence}

theorem drawPlay {x k : Nat} (ok : run N (seed N) moves = some s)
    (drawn : draw N s x k = some u) :
    run N (seed N) (moves ++ [.draw x k]) = some u := by
  simp [run_append,ok,run,step,drawn]

theorem progressBlock {out : Option Output}
    (played : run N (seed N) (z.history ++ batch) = some s)
    (ticks : M.length ≤ s.archive.length) (ext : Extends z.labels M)
    (h : Progress P test N M (z.history ++ batch) out) :
    ExtStep P test N z (out.map (singleton M (z.history ++ batch))) := by
  obtain ⟨o,rfl,play,ready⟩ := h
  have exec : step N s o.move = some o.state := by
    have eq := play
    rw [run_append,played] at eq
    change ((step N s o.move).bind fun t => some t) = some o.state at eq
    cases a : step N s o.move <;> rw [a] at eq <;> exact eq
  have len : M.length ≤ o.state.archive.length := by
    apply Nat.le_trans ticks
    apply Nat.le_of_not_gt
    intro lt
    have hp := (retain_step exec).page (List.getElem?_eq_getElem lt)
    simp at hp
  exact ⟨singleton M (z.history ++ batch) o,rfl,⟨play,len,ready⟩,
    ⟨batch ++ [o.move],by simp, List.append_assoc ..⟩,ext⟩

def finish (P : List Site) (N : Nat) (s : State) (L : Ledger) (moves : List Move)
    (Γ : Ctx) (xs : Slots) (A : F) (e : Evidence) : Option Config := do
  let d ← xs[slot A.neg Γ]?
  let c ← call N s (d.2.send id) e
  let o ← dispatch P c
  return singleton L moves o

theorem finish_correct (prg : ProgramOK P N)
    (ok : run N (seed N) z.history = some z.board)
    (active : Active P test N z.labels z.board t Γ w xs pc)
    (no : A.neg ∈ Γ)
    (played : run N (seed N) (z.history ++ batch) = some s)
    (pass : ∀ r, Passage z.board s id r)
    (ticks : M.length ≤ s.archive.length) (ext : Extends z.labels M)
    (yes : Valid N (entry P test) M s (onBoard s.now w.rep w.nums A) e) :
    ExtStep P test N z (finish P N s M (z.history ++ batch) Γ xs A e) := by
  obtain ⟨d,atSlot,old⟩ := slotEvidence active.typed active.valid no
  have m := pass (onBoard z.board.now w.rep w.nums A.neg).grade
  have denial := old.transport m (saturated_run ok) (saturated_run played) ext (Nat.le_refl _)
  rw [send_onBoard m.toGraded (saturated_run ok) (saturated_run played) A.neg w.rep w.nums
    (active.fit.bound no)] at denial
  obtain ⟨c,exec,delivered⟩ := call_correct played denial yes
  have stepOK := progressBlock played ticks ext (dispatch_progress prg delivered)
  simp only [finish,bind,atSlot,Option.bind,exec]
  cases h : dispatch P c <;> rw [h] at stepOK <;> exact stepOK

def makeCommon (P : List Site) (N : Nat) (z : Config) (Γ : Ctx) (xs : Slots)
    (i j : Nat) : Option Config := do
  let x := retained N (seed N) z.history 0
  let u ← draw N z.board x 1
  let y := z.board.now.dots.length+1
  finish P N u z.labels (z.history ++ [.draw x 1]) Γ xs (common i j)
    (.witness y (.pair (.slots [y]) (.pair .atom .atom)))

theorem makeCommon_correct {i j : Nat} (prg : ProgramOK P N)
    (ok : run N (seed N) z.history = some z.board)
    (ticks : z.labels.length ≤ z.board.archive.length)
    (h : Active P test N z.labels z.board (.commonRoof i j) Γ w xs pc) :
    ExtStep P test N z (makeCommon P N z Γ xs i j) := by
  have denied := containsAt_iff.mp (show containsAt Γ (common i j).neg = true from h.checked)
  have room : 5 ≤ z.board.now.budget := h.room
  obtain ⟨u,drawn,_,_⟩ := Regularity.ordinary (Regularity.seed_base ok) (by omega) N 1 (by decide)
  have hi := h.fit.bound denied i (by simp [common,F.obj]; omega)
  have hj := h.fit.bound denied j (by simp [common,F.obj]; omega)
  simp only [makeCommon,bind,drawn,Option.bind]
  exact finish_correct prg ok h denied (drawPlay ok drawn) (Passage.of_draw drawn)
    (Nat.le_trans ticks (archive_le (Passage.of_draw drawn 0))) (Extends.refl _)
    (commonValue (a := w) drawn hi hj)

def makeBank (P : List Site) (N : Nat) (z : Config) (Γ : Ctx) (xs : Slots) :
    Option Config := do
  let x := retained N (seed N) z.history 0
  let s ← draw N z.board x 3
  let a := z.board.now.dots.length+3
  let b := z.board.now.dots.length+4
  let u ← draw N s b 1
  let M := stamp z.labels s.archive.length .bank
  let i := s.now.dots.length
  finish P N u M (z.history ++ [.draw x 3,.draw b 1]) Γ xs banks
    (.witness i (.slots [a,b,i]))

theorem makeBank_correct (prg : ProgramOK P N)
    (ok : run N (seed N) z.history = some z.board)
    (ticks : z.labels.length ≤ z.board.archive.length)
    (h : Active P test N z.labels z.board .bankExists Γ w xs pc) :
    ExtStep P test N z (makeBank P N z Γ xs) := by
  have denied := containsAt_iff.mp (show containsAt Γ banks.neg = true from h.checked)
  have room : 5 ≤ z.board.now.budget := h.room
  obtain ⟨s,first,ct,_⟩ := Regularity.ordinary (Regularity.seed_base ok) (by omega) N 3 (by decide)
  have frame := scaffold first
  obtain ⟨u,second,_,_⟩ := Regularity.ordinary frame.ready (by omega) N 1 (by decide)
  have le := Nat.le_trans ticks (archive_le (Passage.of_draw first 0))
  obtain ⟨len,bank⟩ := finishBank le frame second
  have played := drawPlay (drawPlay ok first) second
  rw [List.append_assoc] at played
  have pass (r : Nat) : Passage z.board u id r := by
    have both := (Passage.of_draw first r).comp (Passage.of_draw second r)
    rw [Nat.min_self] at both
    exact both
  simp only [makeBank,bind,first,second,Option.bind]
  exact finish_correct prg ok h denied played pass len (stamp_ext _ _ _) (bankValue bank)

end TimeTravelZF.Aux.Replay
