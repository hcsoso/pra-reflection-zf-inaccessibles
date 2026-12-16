import TimeTravelZF.BackProgram

/-! In a right-hand failure the new seal keeps the shifted proof on
its birth page. Collection instead crosses a second time. Only the
live denial needs that second shift. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.ReturnPlan
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering Plans

variable {N : Nat} {P : List Site} {z u : Config} {w : Frame} {xs : Slots}
    {batch : List Move}

theorem right_block (ok : run N (seed N) z.history = some z.board)
    (hc : z.control = .special w xs)
    (out : rightCall P N z w xs = some u) (ext : u.history = z.history ++ batch) :
    (specialProgram (backPlan sealReply)).eval (inputs N P z) =
      pair (tape batch) (annotation u) := by
  rw [eval_specialProgram _ _ _ hc]
  unfold rightCall at out
  split at out <;> try contradiction
  rename_i q params hr
  split at out <;> try contradiction
  rename_i B i h yes no
  simp only [bind, Option.bind_eq_some_iff] at out
  obtain ⟨s,hs,o,ho,c,cc,done⟩ := out
  rw [eval_backPlan _ _ _ ok hr hs, eval_sealReply]
  refine resume_after ?_ cc done ext
  simp only [run, hs, Option.bind_some]
  rw [step, nextBase, ho]
  rfl

theorem collect_block (ok : run N (seed N) z.history = some z.board)
    (hc : z.control = .special w xs)
    (out : collectionResponse P N z w xs = some u) (ext : u.history = z.history ++ batch) :
    (specialProgram (backPlan collectionReply)).eval (inputs N P z) =
      pair (tape batch) (annotation u) := by
  rw [eval_specialProgram _ _ _ hc]
  unfold collectionResponse at out
  split at out <;> try contradiction
  rename_i q params hr
  split at out <;> try contradiction
  rename_i B i h y arg no
  simp only [bind, Option.bind_eq_some_iff] at out
  obtain ⟨s,hs,v,hv,o,ho,c,cc,done⟩ := out
  rw [eval_backPlan _ _ _ ok hr hs, eval_collectionReply]
  refine resume_after ?_ cc done ext
  simp only [run, hs, Option.bind_some]
  rw [step, nextBase, hv, Option.bind_some, ho]
  rfl

/-- Slot zero holds the original denial. Slot i+1 contains the challenge
at i. The two lookups must use the same saved dependency list. -/
def selectPlan : Program 3 :=
  let deps : Program 3 := .proj 0
  let i : Program 3 := .proj 1
  let neg := getDefault.apply₂ deps (inc i 1)
  let proof := fixed 2 (mk (.proj 2) neg)
  mk (tagP deps) (fixed 4 (mk i proof))

theorem slot_get {i : Nat} {p : Body × Evidence} (h : xs[i]? = some p) :
    getDefault.eval (two (slotsCode xs) i) = evidenceCode p.2 := by
  rw [slotsCode, eval_getDefault, List.getD, List.getElem?_map, h]
  rfl

theorem eval_selectPlan {s : State} {i : Nat} {p : Evidence} {c : Resumption}
    (h : Least.select N s xs i p = some c) :
    ∃ d a, selectPlan.eval (three (slotsCode xs) i (evidenceCode p)) =
      pair (evidenceCode d) (evidenceCode a) ∧ call N s d a = some c := by
  simp only [Least.select, bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨B,d⟩,hd,⟨C,neg⟩,hn,hc⟩ := h
  refine ⟨d,.number i (.pair p neg),?_,hc⟩
  have first : tag (slotsCode xs) = evidenceCode d := by
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases Option.some.inj hd
      rw [slots_cons, tag_node]
  simp only [selectPlan, mk, fixed, lit, inc, app₂, project, first₃, second₃, last₃,
    eval_tagP, first, eval_constNat, eval_add, slot_get hn, eval_pairCode, eval_nodeCode,
    evidenceCode]

def minimumReply : Program 3 :=
  let payload := bodyP head
  let i := fst payload
  let p := snd (bodyP (snd payload))
  mk (lit 0) (selectPlan.apply₃ (bodyP slots) i p)

private theorem min_expr (N : Nat) (z : Config) (w : Frame) (B : Body)
    (i : Nat) (h p : Evidence) (deps : Slots) :
    minimumReply.eval (specialInput N z w ((B,.number i (.pair h p)) :: deps)) =
      pair 0 (selectPlan.eval (three (slotsCode deps) i (evidenceCode p))) := by
  simp only [minimumReply, specialInput, head, slots, fst, snd, mk, lit, eval_bodyP,
    eval_tagP, app₁, app₂, app₃, project, last₃, eval_rightCode, eval_leftCode, unpair_pair,
    slots_cons, evidenceCode, body_node, tag_node, eval_constNat, eval_pairCode]

theorem minimum_block (hc : z.control = .special w xs)
    (out : Least.again P N z xs = some u) (ext : u.history = z.history ++ batch) :
    (specialProgram minimumReply).eval (inputs N P z) = pair (tape batch) (annotation u) := by
  rw [eval_specialProgram _ _ _ hc]
  simp only [Least.again, bind, Option.bind_eq_some_iff] at out
  obtain ⟨c,resp,done⟩ := out
  unfold Least.respond at resp
  split at resp <;> try contradiction
  obtain ⟨d,a,eq,callOk⟩ := eval_selectPlan resp
  rw [min_expr, eq]
  exact resume_after (moves := []) rfl callOk done ext

end TimeTravelZF.Aux.Replay.Numeric.ReturnPlan
