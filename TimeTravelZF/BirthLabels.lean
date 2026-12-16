import TimeTravelZF.ReplayImage

/-! Annotations are indexed by birth tick. Copies keep the same tick,
even when their slot numbers and remaining credits change. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

inductive Label where
  | row (n : Nat)
  | bank
  | insert (C : ZF.Formula) (coords : List Nat)
  deriving DecidableEq

abbrev Ledger := List (Option Label)

def Extends (L M : Ledger) : Prop := ∀ {i : Nat} {l}, L[i]? = some l → M[i]? = some l

variable {L M K : Ledger} {s u : State} {f : Nat → Nat} {r i j n : Nat} {l : Label}

theorem Extends.refl (L : Ledger) : Extends L L := fun h => h

theorem Extends.trans (h : Extends L M) (k : Extends M K) : Extends L K :=
  fun e => k (h e)

theorem Extends.append (L R : Ledger) : Extends L (L ++ R) := by
  intro i l h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose,h]

def Tagged (L : Ledger) (s : State) (i : Nat) (l : Label) : Prop :=
  ∃ d, s.now.dots[i]? = some d ∧ d.roof = false ∧ L[d.tick]? = some (some l)

theorem Tagged.unique {k : Label} (h : Tagged L s i l) (e : Tagged L s i k) : l = k := by
  obtain ⟨d,hd,_,hl⟩ := h
  obtain ⟨a,ha,_,hk⟩ := e
  cases Option.some.inj (hd.symm.trans ha)
  exact Option.some.inj (Option.some.inj (hl.symm.trans hk))

theorem Tagged.bound (h : Tagged L s i l) : i < s.now.dots.length := by
  obtain ⟨_,hd,_⟩ := h
  exact (List.getElem?_eq_some_iff.mp hd).choose

theorem Tagged.carry (h : Tagged L s i l) (m : Passage s u f r) (ext : Extends L M) :
    Tagged M u (f i) l := by
  obtain ⟨d,hd,roof,tag⟩ := h
  obtain ⟨e,he,tick,hr,_⟩ := m.copy.lookup hd
  exact ⟨e,he,hr.trans roof,by rw [tick]; exact ext tag⟩

def RoofAt (s : State) (i : Nat) := ∃ d, s.now.dots[i]? = some d ∧ d.roof = true

theorem RoofAt.bound (h : RoofAt s i) : i < s.now.dots.length := by
  obtain ⟨_,hd,_⟩ := h
  exact (List.getElem?_eq_some_iff.mp hd).choose

theorem RoofAt.carry (h : RoofAt s i) (m : Passage s u f r) : RoofAt u (f i) := by
  obtain ⟨_,hd,roof⟩ := h
  obtain ⟨e,he,_,hr,_⟩ := m.copy.lookup hd
  exact ⟨e,he,hr.trans roof⟩

/-- The last link is stored first so that its predecessor is directly available. -/
inductive Chain (L : Ledger) (s : State) : Nat → Nat → List Nat → Prop where
  | zero {i : Nat} : Tagged L s i (.row 0) → Chain L s 0 i []
  | next {i j n : Nat} {xs : List Nat} : Tagged L s i (.row (n+1)) → s.now.below j i = true →
      Chain L s n j xs → Chain L s (n+1) i (j :: xs)

variable {xs : List Nat}

theorem Chain.tag (h : Chain L s n i xs) : Tagged L s i (.row n) := by
  cases h with
  | zero a | next a _ _ => exact a

theorem Chain.carry (h : Chain L s n i xs) (m : Passage s u f r) (ext : Extends L M) :
    Chain M u n (f i) (xs.map f) := by
  induction h with
  | zero a => exact .zero (a.carry m ext)
  | next a path old ih =>
    exact .next (a.carry m ext) (m.below old.tag.bound a.bound path) ih

structure BankAt (L : Ledger) (s : State) (x w i : Nat) : Prop where
  tag : Tagged L s i .bank
  base : x < s.now.dots.length
  roof : RoofAt s w
  lower : s.now.below x w = true
  upper : s.now.below w i = true

theorem BankAt.carry {x w : Nat} (h : BankAt L s x w i) (m : Passage s u f r)
    (ext : Extends L M) : BankAt M u (f x) (f w) (f i) :=
  ⟨h.tag.carry m ext,m.toGraded.valid h.base,h.roof.carry m,
    m.below h.base h.roof.bound h.lower,m.below h.roof.bound h.tag.bound h.upper⟩

end TimeTravelZF.Aux.Replay
