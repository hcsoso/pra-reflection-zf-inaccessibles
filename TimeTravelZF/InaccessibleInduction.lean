import TimeTravelZF.InaccessibleStopping
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping

open Arithmetic.PRLogic Arithmetic.HistoryInduction
namespace Induction

def Legal (n N : Nat) (h : List Move) := legal n N h = true
def Codes (n : Nat) (q : Program 2) :=
  ∀ N i, q.eval (two N i) = 1 ↔ legalCode n N i = true
def Extends (q : Program 2) :=
  ∀ h k, q.eval (two (tape h) (tape k)) = 1 ↔ Proper h k

variable {m n : Nat} {g : Language} (F : Family m) (ρ : Fin m → Nat)
def propertyAt (h : List Move) : Prop :=
  F.property.Holds (Fin.cases (tape h) ρ)

theorem member_iff (hl : Codes n g.legal) (i : Nat) :
    (member g F).Holds (Fin.cases i ρ) ↔
      ∃ h, tape h = i ∧ Legal n (budget F ρ) h ∧ propertyAt F ρ h := by
  simp only [member, Formula.Holds, Term.eval_binary, Term.eval_unary, Term.eval_rename]
  change g.legal.eval (two (budget F ρ) i) = 1 ∧ F.property.Holds (Fin.cases i ρ) ↔ _
  rw [hl, legalCode_iff]
  constructor
  · rintro ⟨⟨h, rfl, legal⟩, ok⟩
    exact ⟨h, rfl, legal, ok⟩
  · rintro ⟨h, rfl, legal, ok⟩
    exact ⟨⟨h, rfl, legal⟩, ok⟩

theorem more_iff (hl : Codes n g.legal) (hp : Extends g.proper) (h : List Move) :
    (more g F).Holds (Fin.cases (tape h) ρ) ↔
      ∃ k, Legal n (budget F ρ) k ∧ Proper h k ∧ propertyAt F ρ k := by
  have skip (x : Nat) :
      (Fin.cases x (Fin.cases (tape h) ρ) : Fin (m+2) → Nat) ∘
        (Fin.cases 0 (fun i ↦ i.succ.succ) : Fin (m+1) → Fin (m+2)) =
      Fin.cases x ρ := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  simp only [more, Formula.Holds, Term.eval_binary, Formula.holds_rename, skip]
  change (∃ j, g.proper.eval (two (tape h) j) = 1 ∧
    (member g F).Holds (Fin.cases j ρ)) ↔ _
  constructor
  · rintro ⟨j, ext, mem⟩
    obtain ⟨k, rfl, ok, holds⟩ := (member_iff F ρ hl j).mp mem
    exact ⟨k, ok, (hp h k).mp ext, holds⟩
  · rintro ⟨k, ok, ext, holds⟩
    exact ⟨_, (hp h k).mpr ext, (member_iff F ρ hl _).mpr ⟨k, rfl, ok, holds⟩⟩

/-- The object axiom quantifies over precisely the history family in the paper. -/
theorem instance_iff (hl : Codes n g.legal) (hp : Extends g.proper) :
    (instanceFor g F).Holds ρ ↔ MaximalityAt (Legal n (budget F ρ)) (propertyAt F ρ) := by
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


def language (n : Nat) : Language := ⟨Machine.legality n,proper⟩

theorem maximality (n : Nat) :
    (instanceFor (language n) F).Holds ρ ↔
      MaximalityAt (Legal n (budget F ρ)) (propertyAt F ρ) :=
  instance_iff F ρ (Machine.legalityOK n) proper_iff

end Induction
end TimeTravelZF.Inaccessible
