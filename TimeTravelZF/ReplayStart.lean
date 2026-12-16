import TimeTravelZF.CutStep
import TimeTravelZF.CompilerInput

/-! Connect the contradiction checker to the initial replay state.
The budget here accounts for ordinary height and cut grades. Additional
nonlogical instructions can require a larger budget. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game Arithmetic Arithmetic.Stopping Coding

def emptyFrame : Frame := ⟨.positive,0,[],.numEq .zero .zero,[],[]⟩
def cutTable (t : Tree) := sites t 0 0 []
def cutBudget (t : Tree) := max (5 + 4*height t) (budgetFor (cutTable t))

theorem startup (p : Nat) (ok : Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1) :
    ∃ t, compileTree p = some t ∧ Ordered (cutTable t) ∧
      ∀ (special : EntryTest) (N : Nat), cutBudget t ≤ N →
        1 ≤ N ∧ budgetFor (cutTable t) ≤ N ∧
        Active (cutTable t) special N [none,none] (seed N) t [] emptyFrame [] 0 := by
  obtain ⟨t,eq,checked⟩ := (compileTree_exact p).mp ok
  refine ⟨t,eq,sites_ordered t checked,?_⟩
  intro special N le
  obtain ⟨heightOk,gradeOk⟩ := Nat.max_le.mp le
  refine ⟨by omega,gradeOk,checked,⟨[],[],rfl,?_⟩,heightOk,rfl,?_,rfl,?_⟩
  · simp [emptyFrame,cutTable]
  · simp [FitsFrame,emptyFrame]
  · simp [Holds]

variable {N pc : Nat} {L : Ledger} {s : State} {moves : List Move}
    {P : List Site} {special : EntryTest} {A : F} {t : Tree} {Γ Δ : Ctx}
    {w : Frame} {xs : Slots} {check : EntryTest}

theorem slotEvidence (typed : xs.map Prod.fst = types s w Γ)
    (good : Holds N check L s xs) (mem : A ∈ Γ) :
    ∃ e, xs[slot A Γ]? = some (onBoard s.now w.rep w.nums A,e) ∧
      Valid N check L s (onBoard s.now w.rep w.nums A) e := by
  have read := congrArg (fun l : List Body => l[slot A Γ]?) typed
  simp only [types,List.getElem?_map,slot_spec mem,Option.map_some] at read
  obtain ⟨⟨B,e⟩,atSlot,eq⟩ := Option.map_eq_some_iff.mp read
  change B = _ at eq
  subst B
  exact ⟨e,atSlot,good _ (List.mem_of_getElem? atSlot)⟩

def clash (N : Nat) (s : State) (Γ : Ctx) (A : F) (xs : Slots) : Option Resumption := do
  let yes ← xs[slot A Γ]?
  let no ← xs[slot A.neg Γ]?
  call N s no.2 yes.2

theorem clashStep (ok : run N (seed N) moves = some s)
    (h : Active P special N L s (.clash A) Γ w xs pc) :
    ∃ c, clash N s Γ A xs = some c ∧ Delivered N (entry P special) L moves c := by
  have checked := h.checked
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at checked
  obtain ⟨e,yes,positive⟩ := slotEvidence h.typed h.valid checked.1
  obtain ⟨d,no,negative⟩ := slotEvidence h.typed h.valid checked.2
  obtain ⟨c,exec,good⟩ := call_correct ok (A := onBoard s.now w.rep w.nums A) negative positive
  exact ⟨c,by simp [clash,yes,no,exec],good⟩

theorem restoreCut {c : Resumption} (order : Ordered P)
    (h : Delivered N (entry P special) L moves c) (kind : c.frame.kind = .positive) :
    ∃ site, P[c.frame.code]? = some site ∧
      run N (seed N) (moves ++ [c.move]) = some c.out ∧
      Active P special N L c.out site.child (site.hole :: site.ctx) c.frame c.inputs
        (c.frame.code+1) := by
  obtain ⟨p,code,active⟩ := resumeSite order h kind
  exact ⟨p,code,h.legal,active⟩

theorem selectSlots (typed : xs.map Prod.fst = types s w Γ)
    (good : Holds N check L s xs) (ok : selectable Γ Δ = true) :
    ∃ ys, selectEvidence Γ Δ xs = some ys ∧ ys.map Prod.fst = types s w Δ ∧
      Holds N check L s ys := by
  rw [selectable_iff] at ok
  induction Δ with
  | nil => exact ⟨[],rfl,rfl,by simp [Holds]⟩
  | cons A Δ ih =>
    obtain ⟨e,atSlot,v⟩ := slotEvidence typed good (ok A (List.mem_cons_self ..))
    obtain ⟨ys,select,typesOk,valid⟩ := ih (fun a h => ok _ (List.mem_cons_of_mem _ h))
    refine ⟨(onBoard s.now w.rep w.nums A,e) :: ys,?_,?_,?_⟩
    · simp [selectEvidence] at select ⊢
      simp [atSlot,select]
    · rw [List.map_cons,typesOk]; rfl
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact v
      · exact valid y h

end TimeTravelZF.Aux.Replay
