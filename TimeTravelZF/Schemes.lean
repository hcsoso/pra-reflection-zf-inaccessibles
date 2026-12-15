import TimeTravelZF.HistoryCodes
import TimeTravelZF.Maximality
import TimeTravelZF.PairPrograms
import TimeTravelZF.Prefixes

/-!
# Interpreting the two arithmetic schemes on the same histories

Both schemes share a numerical legality test. Its correctness is an explicit premise.
The maximality axiom only examines the extension test after checking legality of
both endpoints. A failed decode cannot provide an existential witness.
-/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic
open Game PRLogic Stopping

/-- Correctness of the primitive recursive symbol proposed for legal histories. -/
def CodesLegal (l : Program 2) : Prop :=
  ∀ N h, l.eval (two N h) = 1 ↔ legalCode N h = true

namespace Stopping

def onHistories (l : Program 2) : GameCode := ⟨.nodeCode, l⟩

theorem eval_history (f : Program 3) (N a : Nat) (stream : Nat → Move)
    (moves : ∀ i, f.eval (three N a i) = (stream i).code) (j : Nat) :
    (history .nodeCode f).eval (three j N a) = historyCode (Prefixes.first stream j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [history_succ, ih, moves, Program.eval_nodeCode]
    simp only [Prefixes.first, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      historyCode_snoc]

theorem stop_iff {l : Program 2} (hl : CodesLegal l) (f : Program 3) :
    (stop (onHistories l) f).Holds Fin.elim0 ↔
      ∀ a b, ∃ i, ¬ legalCode (b + 1)
        ((history .nodeCode f).eval (three i (b+1) a)) = true := by
  simp only [stop, GameCode.accepts, onHistories, Formula.neg, Formula.Holds, Term.eval_binary]
  change (∀ a b, ∃ i, ¬ l.eval (two (b+1)
    ((history .nodeCode f).eval (three i (b+1) a))) = 1) ↔ _
  unfold CodesLegal at hl
  simp only [hl]

theorem stop_stream_iff {l : Program 2} (hl : CodesLegal l) (f : Program 3)
    (stream : Nat → Nat → Nat → Move)
    (moves : ∀ N a i, f.eval (three N a i) = (stream N a i).code) :
    (stop (onHistories l) f).Holds Fin.elim0 ↔
      ∀ N a, 0 < N → Prefixes.StopAt (Legal N) (stream N a) := by
  rw [stop_iff hl]
  constructor
  · rintro stops (_ | b) a pos
    · exact (Nat.lt_irrefl 0 pos).elim
    obtain ⟨j, reject⟩ := stops a b
    rw [eval_history f _ _ _ (moves _ _) j, legalCode_code] at reject
    exact ⟨j, reject⟩
  · intro stops a b
    obtain ⟨j, reject⟩ := stops (b+1) a (Nat.succ_pos _)
    exact ⟨j, by rwa [eval_history f _ _ _ (moves _ _) j, legalCode_code]⟩

end Stopping

namespace HistoryInduction

variable {n : Nat} {g : Language} (F : Family n) (ρ : Fin n → Nat)

def CodesProper (p : Program 2) : Prop :=
  ∀ h k, p.eval (two (historyCode h) (historyCode k)) = 1 ↔ Proper h k

def budget : Nat := F.budgetPred.eval ρ + 1

def propertyAt (h : List Move) : Prop :=
  F.property.Holds (Fin.cases (historyCode h) ρ)

theorem member_iff (hl : CodesLegal g.legal) (i : Nat) :
    (member g F).Holds (Fin.cases i ρ) ↔
      ∃ h, historyCode h = i ∧ Legal (budget F ρ) h ∧ propertyAt F ρ h := by
  simp only [member, Formula.Holds, Term.eval_binary, Term.eval_unary, Term.eval_rename]
  change g.legal.eval (two (budget F ρ) i) = 1 ∧ F.property.Holds (Fin.cases i ρ) ↔ _
  rw [hl, legalCode_iff]
  constructor
  · rintro ⟨⟨h, rfl, legal⟩, ok⟩
    exact ⟨h, rfl, legal, ok⟩
  · rintro ⟨h, rfl, legal, ok⟩
    exact ⟨⟨h, rfl, legal⟩, ok⟩

theorem more_iff (hl : CodesLegal g.legal) (hp : CodesProper g.proper) (h : List Move) :
    (more g F).Holds (Fin.cases (historyCode h) ρ) ↔
      ∃ k, Legal (budget F ρ) k ∧ Proper h k ∧ propertyAt F ρ k := by
  have skip (x : Nat) :
      (Fin.cases x (Fin.cases (historyCode h) ρ) : Fin (n+2) → Nat) ∘
        (Fin.cases 0 (fun i ↦ i.succ.succ) : Fin (n+1) → Fin (n+2)) =
      Fin.cases x ρ := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  simp only [more, Formula.Holds, Term.eval_binary, Formula.holds_rename, skip]
  change (∃ j, g.proper.eval (two (historyCode h) j) = 1 ∧
    (member g F).Holds (Fin.cases j ρ)) ↔ _
  constructor
  · rintro ⟨j, ext, mem⟩
    obtain ⟨k, rfl, ok, holds⟩ := (member_iff F ρ hl j).mp mem
    exact ⟨k, ok, (hp h k).mp ext, holds⟩
  · rintro ⟨k, ok, ext, holds⟩
    exact ⟨_, (hp h k).mpr ext, (member_iff F ρ hl _).mpr ⟨k, rfl, ok, holds⟩⟩

/-- The object axiom quantifies over precisely the history family in the paper. -/
theorem instance_iff (hl : CodesLegal g.legal) (hp : CodesProper g.proper) :
    (instanceFor g F).Holds ρ ↔ MaximalityAt (Legal (budget F ρ)) (propertyAt F ρ) := by
  simp only [instanceFor, nonempty, maximal, Formula.neg, Formula.Holds]
  constructor
  · rintro last ⟨h, ok, holds⟩
    obtain ⟨i, mem, stop⟩ := last ⟨_, (member_iff F ρ hl _).mpr ⟨h, rfl, ok, holds⟩⟩
    obtain ⟨k, rfl, legal, valid⟩ := (member_iff F ρ hl i).mp mem
    exact ⟨k, legal, valid, fun v hv ext q ↦
      stop ((more_iff F ρ hl hp k).mpr ⟨v, hv, ext, q⟩)⟩
  · rintro last ⟨i, mem⟩
    obtain ⟨h, _, ok, holds⟩ := (member_iff F ρ hl i).mp mem
    obtain ⟨k, legal, valid, stop⟩ := last ⟨h, ok, holds⟩
    refine ⟨_, (member_iff F ρ hl _).mpr ⟨k, rfl, legal, valid⟩, ?_⟩
    intro extend
    obtain ⟨v, hv, ext, q⟩ := (more_iff F ρ hl hp k).mp extend
    exact stop v hv ext q

end HistoryInduction
end TimeTravelZF.Arithmetic
