import TimeTravelZF.BookRoots

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
/-- Each entry remembers the two binder depths at that occurrence. -/
structure Site where
  tree : Tree
  objs : Nat
  nums : Nat
  gamma : Ctx

def Site.Valid (s : Site) :=
  Normal s.tree s.gamma ∧ s.tree.check s.objs s.nums s.gamma = true

set_option autoImplicit true in
inductive Reach : Site → List Bool → Site → Prop where
  | here : Reach z [] z
  | keep : Reach ⟨u,a,b,H⟩ p z → Reach ⟨.keep H u,a,b,Γ⟩ (false :: p) z
  | left : Reach ⟨u,a,b,A :: Γ⟩ p z → Reach ⟨.cut A u v,a,b,Γ⟩ (false :: p) z
  | right : Reach ⟨v,a,b,A.neg :: Γ⟩ p z → Reach ⟨.cut A u v,a,b,Γ⟩ (true :: p) z
  | unpack : Reach ⟨u,a,b,A :: B :: Γ⟩ p z → Reach ⟨.unpack A B u,a,b,Γ⟩ (false :: p) z
  | obj : Reach ⟨u,a+1,b,A :: Γ.map F.lift⟩ p z → Reach ⟨.witness A u,a,b,Γ⟩ (false :: p) z
  | num : Reach ⟨u,a,b+1,A :: Γ.map F.liftN⟩ p z → Reach ⟨.witnessN A u,a,b,Γ⟩ (false :: p) z

variable {s z : Site} {p : List Bool}
theorem Reach.valid (h : Reach s p z) (ok : s.Valid) : z.Valid := by
  induction h with
  | here => exact ok
  | left _ ih =>
    simp only [Site.Valid,Normal,Tree.check,Bool.and_eq_true] at ok
    exact ih ⟨ok.1.1,ok.2.1.2⟩
  | right _ ih =>
    simp only [Site.Valid,Normal,Tree.check,Bool.and_eq_true] at ok
    exact ih ⟨ok.1.2,ok.2.2⟩
  | keep _ ih | unpack _ ih | obj _ ih | num _ ih =>
    simp only [Site.Valid,Normal,Tree.check,Bool.and_eq_true] at ok
    exact ih ⟨ok.1,ok.2.2⟩

theorem Reach.append {y : Site} {q : List Bool}
    (h : Reach s p z) (k : Reach z q y) : Reach s (p ++ q) y := by
  induction h with
  | here => exact k
  | keep _ ih => exact .keep (ih k)
  | left _ ih => exact .left (ih k)
  | right _ ih => exact .right (ih k)
  | unpack _ ih => exact .unpack (ih k)
  | obj _ ih => exact .obj (ih k)
  | num _ ih => exact .num (ih k)

theorem Reach.mem (h : Reach s p z) : p ∈ paths s.tree := by
  induction h <;> simp [paths,rootPath, *]

theorem reachable {t : Tree} (mem : p ∈ paths t) (a b : Nat) (Γ : Ctx) :
    ∃ z, Reach ⟨t,a,b,Γ⟩ p z := by
  induction t generalizing p a b Γ <;>
    simp only [paths,List.mem_cons,List.mem_append,List.mem_map,List.not_mem_nil] at mem <;>
    rcases mem with rfl | h
  all_goals try exact ⟨_, .here⟩
  all_goals try contradiction
  case cut A u v left right =>
    rcases h with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · obtain ⟨z,hz⟩ := left hq a b (A :: Γ)
      exact ⟨z,.left hz⟩
    · obtain ⟨z,hz⟩ := right hq a b (A.neg :: Γ)
      exact ⟨z,.right hz⟩
  all_goals obtain ⟨q,hq,rfl⟩ := h
  case keep H u ih =>
    obtain ⟨z,hz⟩ := ih hq a b H
    exact ⟨z,.keep hz⟩
  case unpack A B u ih =>
    obtain ⟨z,hz⟩ := ih hq a b (A :: B :: Γ)
    exact ⟨z,.unpack hz⟩
  case witness A u ih =>
    obtain ⟨z,hz⟩ := ih hq (a+1) b (A :: Γ.map F.lift)
    exact ⟨z,.obj hz⟩
  case witnessN A u ih =>
    obtain ⟨z,hz⟩ := ih hq a (b+1) (A :: Γ.map F.liftN)
    exact ⟨z,.num hz⟩

end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
