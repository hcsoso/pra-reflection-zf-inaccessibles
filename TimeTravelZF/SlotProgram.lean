import TimeTravelZF.LowerInstruction
import TimeTravelZF.EdgeSelect

/-! A numerical implementation of first-match evidence selection.
Only the syntax of the source context participates in equality tests.
Distinct slots carrying the same formula can have different evidence. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Coding Stopping

private theorem pair_eq (a b c d : Nat) : pair a b = pair c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    simpa only [unpair_pair, Prod.mk.injEq] using congrArg unpair h
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem node_eq (a b c d : Nat) : node a b = node c d ↔ a = c ∧ b = d := by
  change pair a b + 1 = pair c d + 1 ↔ _
  rw [Nat.add_right_cancel_iff, pair_eq]

private theorem term_eq (a b : Num) : a.code = b.code ↔ a = b := by
  constructor
  · intro h
    simpa only [Signed.Term.decode_code, Option.some.injEq] using congrArg Signed.Term.decode h
  · rintro rfl
    rfl

theorem formulaCode_eq (A B : F) : formulaCode A = formulaCode B ↔ A = B := by
  induction A generalizing B <;> cases B <;>
    simp [formulaCode, node_eq, pair_eq, term_eq, *]

private def firstMatch : Program 3 :=
  ifOne (equalP (.proj 0) (.proj 2)) (constNat 3 0) (add.apply₂ (.proj 1) (constNat 3 1))

def findSlot : Program 2 := Lists.fold (constNat 1 0) firstMatch

theorem eval_findSlot (Γ : Ctx) (A : F) :
    findSlot.eval (two (listCode formulaCode Γ) (formulaCode A)) = slot A Γ := by
  induction Γ with
  | nil => rfl
  | cons B Γ ih =>
    unfold findSlot at *
    rw [listCode_cons, Lists.fold_cons, ih, slot]
    simp only [firstMatch, eval_ifOne, eval_equalP, project, first₃, second₃, last₃,
      formulaCode_eq, eval_constNat, app₂, eval_add, eq_comm (a := B)]

def readSlot : Program 3 :=
  pred.apply₁ (Lists.lookup.apply₂ (.proj 1) (findSlot.apply₂ (.proj 0) (.proj 2)))

theorem eval_readSlot {Γ : Ctx} {A : F} {xs : Slots} {p : Body × Evidence}
    (h : xs[slot A Γ]? = some p) :
    readSlot.eval (three (listCode formulaCode Γ) (slotsCode xs) (formulaCode A)) =
      evidenceCode p.2 := by
  simp only [readSlot, slotsCode, app₁, app₂, project, first₃, second₃, last₃,
    eval_findSlot, Lists.eval_lookup, List.getElem?_map, h, Option.map, optionNatCode,
    id_eq, eval_pred, Nat.add_sub_cancel]

private def grab : Program 2 :=
  readSlot.apply₃ (leftCode.apply₁ (.proj 1)) (rightCode.apply₁ (.proj 1)) (.proj 0)

def selectSlots : Program 3 :=
  (Lists.transform grab).apply₂ (.proj 1) (pairCode.apply₂ (.proj 0) (.proj 2))

theorem eval_selectSlots {Γ Δ : Ctx} {xs ys : Slots} (h : selectEvidence Γ Δ xs = some ys) :
    selectSlots.eval (three (listCode formulaCode Γ) (listCode formulaCode Δ) (slotsCode xs)) =
      slotsCode ys := by
  simp only [selectSlots, app₂, project, first₃, second₃, last₃, eval_pairCode]
  induction Δ generalizing ys with
  | nil =>
    simp [selectEvidence] at h
    subst ys
    rfl
  | cons A Δ ih =>
    have e : (xs[slot A Γ]?).bind (fun x =>
        (selectEvidence Γ Δ xs).bind (fun tail => some (x :: tail))) = some ys := by
      simpa [selectEvidence] using h
    obtain ⟨x,hx,hh⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨tail,ht,eq⟩ := Option.bind_eq_some_iff.mp hh
    cases Option.some.inj eq
    have get : grab.eval (two (formulaCode A) (pair (listCode formulaCode Γ) (slotsCode xs))) =
        evidenceCode x.2 := by
      simp only [grab, app₁, app₃, project, first₂, last₂, eval_leftCode, eval_rightCode,
        unpair_pair, eval_readSlot hx]
    specialize ih ht
    unfold Lists.transform at *
    rw [listCode_cons, Lists.fold_cons, ih]
    simp only [app₂, project, first₃, second₃, last₃, get, eval_nodeCode]
    rfl

end TimeTravelZF.Aux.Replay.Numeric
