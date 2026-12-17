import TimeTravelZF.ZeroBirth
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Zero
open Game (companion companion_iff)
variable {N i j x z : Nat} {a b : List Game.Dot} {g f : Dots.Edges}
variable {k m d : Game.Dot}
variable {p q : Game.Board} {s : Game.State} {t : State}

def inserts : Nat → Nat → Nat → List Birth
  | 0, _, _ => []
  | k+1, x, len => .insert x :: inserts k len (len+1)

def batch (k x len : Nat) := inserts k x len ++ List.replicate k (.roof 0)

theorem Match.roofs (h : Match s t) (N r : Nat) :
    ∃ u, births 0 (N+1) t true (List.replicate r (.roof 0)) = some u ∧
      Match (Game.roofs N r s) u := by
  induction r generalizing s t with
  | zero => exact ⟨t,rfl,h⟩
  | succ r ih =>
    obtain ⟨u,hu,rel⟩ := h.birth N none true rfl (by simp)
    obtain ⟨v,hv,last⟩ := ih rel
    refine ⟨v,?_,last⟩
    rw [List.replicate_succ,births,show Birth.roof 0 = instruction none from rfl,hu]
    exact hv

theorem Match.chain (h : Match s t) (N k x : Nat) (c : Bool)
    (lt : x < s.now.dots.length) :
    ∃ u, births 0 (N+1) t c (inserts k x s.now.dots.length) = some u ∧
      Match (Game.inserts N k x s) u := by
  induction k generalizing s t x c with
  | zero => exact ⟨t,rfl,h⟩
  | succ k ih =>
    obtain ⟨u,hu,rel⟩ := h.birth N (some x) c (by simp [lt]) (by simp)
    have len : (s.birth N (some x)).now.dots.length = s.now.dots.length+1 := by
      simp [Game.State.birth]
    obtain ⟨v,hv,last⟩ := ih rel s.now.dots.length true (by rw [len]; omega)
    rw [len] at hv
    refine ⟨v,?_,last⟩
    rw [inserts,births,show Birth.insert x = instruction (some x) from rfl,hu]
    exact hv

theorem Match.batchOK (h : Match s t) (N k x : Nat) (pos : 0 < k)
    (lt : x < s.now.dots.length) :
    ∃ u, births 0 (N+1) t false (batch k x s.now.dots.length) = some u ∧
      Match (Game.roofs N k (Game.inserts N k x s)) u := by
  obtain ⟨u,hu,rel⟩ := h.chain N k x false lt
  obtain ⟨v,hv,last⟩ := rel.roofs N k
  refine ⟨v,?_,last⟩
  rw [batch,many,hu]
  cases k with
  | zero => omega
  | succ => exact hv

def initial : Move := .draw [.roof 0,.roof 0]

theorem initialOK (N : Nat) :
    ∃ t, step 0 (N+1) (seed 0 (N+1)) initial = some t ∧ Match (Game.seed N) t := by
  let s : Game.State := ⟨[],⟨[],⟨[],[]⟩,N,none⟩⟩
  let a := seed 0 (N+1)
  let t := {a with now := {a.now with counter := N}}
  have rel : Match s t := ⟨⟨[],empty,rfl⟩,rfl,by simp [s]⟩
  obtain ⟨u,hu,r⟩ := rel.birth N none false rfl (by simp [s])
  obtain ⟨v,hv,last⟩ := r.birth N none true rfl (by simp)
  refine ⟨v,?_,last⟩
  change births 0 (N+1) t false [instruction none,instruction none] = some v
  rw [births,hu,Option.bind_some,births,hv]
  rfl

end TimeTravelZF.Inaccessible.Zero
