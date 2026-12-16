import TimeTravelZF.CollectionBridge

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Trigger
open Game

variable {N q k x y : Nat} {s o : State} {L : Ledger} {C : ZF.Formula}
    {params : List Nat} {check : EntryTest} {arg no : Evidence} {moves : List Move}

def collected (s : State) (y q : Nat) (arg : Evidence) :=
  Evidence.witness y (.pair (.slots [offset s q]) (arg.send id))

theorem ReadyCollect.finish (h : ReadyCollect N check L s x y q k params C arg no)
    (sa : s.now.Saturated) (ok : run N (seed N) moves = some o) (trip : Crossed N s o x y q) :
    ∃ c, call N o (no.send (offset s)) (collected s y q arg) = some c ∧
      Delivered N check L moves c := by
  have sb := saturated_run ok
  have hq := (List.getElem?_eq_some_iff.mp h.upper).choose
  have early : ∀ i, i < params.length → coords params i < s.now.dots.length := by
    intro i hi
    have lt := h.early i hi
    omega
  have width := (F.embed_fits h.scopeOK 0).1
  have limit := target_width h.scopeOK
  have paid := h.paid
  have future := trip.future
  have past := trip.past (sourceGrade (F.embed C))
  have yes := h.yes.transport past sa sb (Extends.refl _)
    (by unfold onBoard actual; rw [grade_close]; exact Nat.le_refl _)
  rw [send_onBoard past.toGraded sa sb _ _ _ (pair_valid width h.member h.witness early)] at yes
  have deny := h.denied.transport future sa sb (Extends.refl _) (by
    unfold onBoard actual; rw [Body.grade,grade_close,target_grade]; omega)
  rw [Body.send,send_onBoard future.toGraded sa sb _ _ _ (pair_valid limit h.member hq early)] at deny
  have eq : offset s ∘ pairEnv x q (coords params) =
      pairEnv (offset s x) (offset s q) (offset s ∘ coords params) := by
    funext i
    match i with | 0 | 1 | _+2 => rfl
  rw [eq] at deny
  have hy := past.toGraded.valid h.witness
  have roof : RoofAt s q := ⟨_,h.upper,rfl⟩
  have top := roof.carry future
  have mem : Valid N check L o (.mem (pt o y) (pt o (offset s q))) (.slots [offset s q]) :=
    .member hy top.bound trip.below (.roof top)
  have hit := yes.representatives (σ := pairEnv (offset s x) y (offset s ∘ coords params)) sb
    (by
      intro i hi
      match i with
      | 0 => exact trip.member
      | 1 => exact sb.refl hy
      | j+2 => exact trip.params _ (h.early j (by omega)))
  exact call_correct ok deny (hit_value hy mem hit)

end TimeTravelZF.Aux.Replay.Trigger
