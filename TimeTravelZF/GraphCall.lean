import TimeTravelZF.NumericCall

/-! Equality of point names transports formulas. It must not replace
a supporting roof or a paid key by a different individual. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game GraphFacts

variable {N pc : Nat} {s : State} {L : Ledger} {check test : EntryTest}
  {P : List Site} {t : Tree} {Γ : Ctx} {xs : Slots} {w : Frame}
  {e d : Evidence} {moves : List Move} {a b c : Ref}

theorem Valid.sameRef (v : Valid N check L s (.eq a b) e) (sat : s.now.Saturated) : a = b := by
  cases v with
  | equal _ _ eq => exact congrArg Ref.point (point_eq sat eq)

theorem Valid.edge (v : Valid N check L s (.mem a b) e) (sat : s.now.Saturated) :
    Valid N check L s (.prec a b) .atom := by
  cases v with
  | member hi hj path _ => exact .path hi hj path
  | sealedMem p _ _ _ =>
    have bounds {i j : Nat} (h : s.now.below i j = true) :
        i < s.now.dots.length ∧ j < s.now.dots.length := by
      obtain ⟨_,_,eq⟩ := sat
      rw [Board.below,eq,List.contains_iff_mem] at h
      exact down_bounds h
    exact .path (bounds p.path).1 (bounds p.path).2 p.path

theorem Valid.pathData (v : Valid N check L s (.prec a b) e) :
    ∃ i j, a = pt s i ∧ b = pt s j ∧ i < s.now.dots.length ∧
      j < s.now.dots.length ∧ s.now.below i j = true := by
  cases v with
  | path hi hj edge => exact ⟨_,_,rfl,rfl,hi,hj,edge⟩

theorem pt_same {i j : Nat} (sat : s.now.Saturated) (hi : i < s.now.dots.length)
    (hj : j < s.now.dots.length) (eq : pt s i = pt s j) : s.now.same i j = true := by
  obtain ⟨g,r,h⟩ := sat
  simp only [pt,point,h,Ref.point.injEq] at eq
  rw [Board.same,h,List.contains_iff_mem]
  exact (key_iff hi hj).mp eq

theorem Valid.transPath (v : Valid N check L s (.prec a b) e)
    (u : Valid N check L s (.prec b c) d) (sat : s.now.Saturated) :
    Valid N check L s (.prec a c) .atom := by
  obtain ⟨i,j,rfl,rfl,hi,hj,ij⟩ := v.pathData
  obtain ⟨k,l,eq,rfl,hk,hl,kl⟩ := u.pathData
  have jk := pt_same sat hj hk eq
  refine .path hi hl ?_
  obtain ⟨_,_,h⟩ := sat
  simp only [Board.below,Board.same,h,List.contains_iff_mem] at ij kl jk ⊢
  exact down_trans ij (same_down_same jk kl (same_refl hl))

theorem Valid.coverPath (roof : Valid N check L s (.roof b) e)
    (path : Valid N check L s (.prec a b) d) (sat : s.now.Saturated) :
    Valid N check L s (.mem a b) e := by
  obtain ⟨i,j,rfl,bj,hi,hj,edge⟩ := path.pathData
  cases roof with
  | roof key =>
    have same := pt_same sat hj key.bound bj.symm
    refine .member hi key.bound ?_ (.roof key)
    obtain ⟨_,_,h⟩ := sat
    simp only [Board.below,Board.same,h,List.contains_iff_mem] at edge same ⊢
    exact same_down_same (same_refl hi) edge same

def relay (N : Nat) (s : State) (Γ : Ctx) (xs : Slots) (fromF toF : F) :
    Option Resumption := do
  let value ← xs[slot fromF Γ]?
  callWith N s Γ xs toF value.2

def graphCall (N : Nat) (s : State) (Γ : Ctx) (xs : Slots) : Tree → Option Resumption
  | .trans i _ k => callWith N s Γ xs (.prec i k) .atom
  | .edge i j => callWith N s Γ xs (.prec i j) .atom
  | .cover i b => relay N s Γ xs (.roof b) (.mem i b)
  | .refl i => callWith N s Γ xs (.eq i i) .atom
  | .eqMember i j b => relay N s Γ xs (.mem j b) (.mem i b)
  | .eqContainer i j a => relay N s Γ xs (.mem a j) (.mem a i)
  | .eqCoord _ j k => callWith N s Γ xs (.eq j k) .atom
  | _ => none

def GraphLeaf : Tree → Prop
  | .trans .. | .edge .. | .cover .. | .refl .. | .eqMember .. | .eqContainer ..
  | .eqCoord .. => True
  | _ => False

def atRef (s : State) (w : Frame) (i : Nat) := pt s (w.rep i)

theorem graph_correct (ok : run N (seed N) moves = some s)
    (h : Active P test N L s t Γ w xs pc) (leaf : GraphLeaf t) :
    ∃ c, graphCall N s Γ xs t = some c ∧ Delivered N (entry P test) L moves c := by
  have valid := h.checked
  have sat := saturated_run ok
  cases t <;> try exact False.elim leaf
  all_goals simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at valid
  case trans i j k =>
    obtain ⟨_,_,l⟩ := slotEvidence h.typed h.valid valid.1.1
    obtain ⟨_,_,r⟩ := slotEvidence h.typed h.valid valid.1.2
    exact h.invoke ok valid.2 (Valid.transPath (b := atRef s w j) l r sat)
  case edge =>
    obtain ⟨_,_,v⟩ := slotEvidence h.typed h.valid valid.1
    exact h.invoke ok valid.2 (Valid.edge v sat)
  case cover =>
    obtain ⟨_,atSlot,key⟩ := slotEvidence h.typed h.valid valid.1.1
    obtain ⟨_,_,path⟩ := slotEvidence h.typed h.valid valid.1.2
    rw [graphCall,relay,atSlot]
    exact h.invoke ok valid.2 (Valid.coverPath key path sat)
  case refl i =>
    have hi := h.fit.bound valid i (by simp [F.obj])
    exact h.invoke ok valid (.equal hi hi (sat.refl hi))
  case eqMember i j k =>
    obtain ⟨_,_,equal⟩ := slotEvidence h.typed h.valid valid.1.1
    obtain ⟨e,atSlot,member⟩ := slotEvidence h.typed h.valid valid.1.2
    have eq : atRef s w i = atRef s w j := Valid.sameRef equal sat
    change Valid _ _ _ _ (.mem (atRef s w j) (atRef s w k)) e at member
    rw [← eq] at member
    rw [graphCall,relay,atSlot]
    exact h.invoke ok valid.2 member
  case eqContainer i j k =>
    obtain ⟨_,_,equal⟩ := slotEvidence h.typed h.valid valid.1.1
    obtain ⟨e,atSlot,member⟩ := slotEvidence h.typed h.valid valid.1.2
    have eq : atRef s w i = atRef s w j := Valid.sameRef equal sat
    change Valid _ _ _ _ (.mem (atRef s w k) (atRef s w j)) e at member
    rw [← eq] at member
    rw [graphCall,relay,atSlot]
    exact h.invoke ok valid.2 member
  case eqCoord i j k =>
    obtain ⟨_,_,left⟩ := slotEvidence h.typed h.valid valid.1.1
    obtain ⟨_,_,right⟩ := slotEvidence h.typed h.valid valid.1.2
    have x : atRef s w i = atRef s w j := Valid.sameRef left sat
    have y : atRef s w i = atRef s w k := Valid.sameRef right sat
    have hj := h.fit.bound valid.2 j (by simp [F.obj]; omega)
    have hk := h.fit.bound valid.2 k (by simp [F.obj]; omega)
    exact h.invoke ok valid.2 (.equal hj hk (pt_same sat hj hk (x.symm.trans y)))

end TimeTravelZF.Aux.Replay
