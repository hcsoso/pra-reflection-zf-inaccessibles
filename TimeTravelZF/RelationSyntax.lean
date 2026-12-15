import TimeTravelZF.BoundedOrdered
import TimeTravelZF.RawTransport

/-! Restricted relation coding. For a matrix A on [x,y,parameters],
r counts all slots in front of the original block of parameters. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Relation
open ZF F

def args (i j r : Nat) := push i (push j (fun k => k+r))
def atPair (A : Formula) (i j r : Nat) := embed (A.rename (args i j r))

def domain (A : Formula) (v i j r : Nat) :=
  conj (mem i (v+r)) (conj (mem j (v+r)) (atPair A i j r))

def entry (f x y : Nat) := embed (Omega.entry f x y)

def selected (A : Formula) (v : Nat) : Formula :=
  .ex (.ex (.conj (.mem 0 (v+3)) (.conj (.mem 1 (v+3))
    (.conj (Omega.ordered 0 1 2) (A.rename (args 0 1 3))))))

def lawAt (A : Formula) (v d : Nat) := exactMembers (test d (selected A v))

def condition (A : Formula) (v : Nat) :=
  all (all ((entry 2 0 1).iff (domain A v 0 1 3)))

def codeExists (A : Formula) (v : Nat) := ex (condition A v)

def criterion (A : Formula) (v : Nat) :=
  conj (mem 0 (v+6)) (conj (mem 1 (v+6))
    (conj (orderedAt 0 1 2) (atPair A 0 1 6)))

def selectedAt (A : Formula) (v : Nat) := ex (ex (criterion A v))

def readAt (A : Formula) (v d : Nat) :=
  (mem 0 3).iff (conj (mem 0 (d+4)) (selectedAt A v))

variable {A : Formula} {v n m d : Nat} {Γ : Ctx}

theorem selectedScope (sc : A.Scoped (n+2)) (hv : v < n) :
    (selected A v).Scoped (n+1) := by
  have hp : (Omega.ordered 0 1 2).Scoped 3 := by decide
  simp only [selected, Formula.scoped_ex, Formula.scoped_conj, Formula.scoped_mem]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, Formula.scoped_mono hp (by omega), ?_⟩
  apply Formula.scoped_rename sc
  intro k hk
  match k with
  | 0 => exact Nat.succ_pos _
  | 1 => change 1 < _; omega
  | k+2 => change k+3 < _; omega

theorem liftAt (A : Formula) (i j r : Nat) :
    (atPair A i j r).lift = atPair A (i+1) (j+1) (r+1) := by
  have e : Nat.succ ∘ args i j r = args (i+1) (j+1) (r+1) := by
    funext k
    match k with | 0 | 1 | _+2 => rfl
  rw [atPair, lift, embed_rename, Formula.rename_comp, e]
  rfl

theorem liftDomain (A : Formula) (v i j r : Nat) :
    (domain A v i j r).lift = domain A v (i+1) (j+1) (r+1) := by
  exact congrArg (fun B => conj (mem (i+1) (v+(r+1))) (conj (mem (j+1) (v+(r+1))) B))
    (liftAt A i j r)

theorem criterionInst (A : Formula) (v : Nat) :
    ((criterion A v).rename (ZF.up (push 2 id))).inst 1 =
      conj (mem 1 (v+4)) (conj (mem 2 (v+4))
        (conj (orderedAt 1 2 0) (atPair A 1 2 4))) := by
  have e : push 1 id ∘ (ZF.up (push 2 id) ∘ args 0 1 6) = args 1 2 4 := by
    funext k
    match k with | 0 | 1 | _+2 => rfl
  simp only [criterion, inst, rename, atPair, embed_rename, Formula.rename_comp, e]
  <;> rfl

/-- When the code has been opened and x,y,p introduced, its membership
law is tested at p. Renaming reaches through both existential binders
of the selecting formula. -/
theorem readLaw (A : Formula) (v d : Nat) :
    (lawAt A v d).lift.lift.lift =
      (all ((mem 0 4).iff (conj (mem 0 (d+5))
        ((selectedAt A v).rename (ZF.up Nat.succ))))) := by
  have e : ZF.up (ZF.up (ZF.up Nat.succ)) ∘
      (ZF.up (ZF.up (ZF.up Nat.succ)) ∘
      (ZF.up (ZF.up (ZF.up Nat.succ)) ∘
      (ZF.up (ZF.up (ZF.up Nat.succ)) ∘ args 0 1 3))) =
      ZF.up (ZF.up (ZF.up Nat.succ)) ∘ args 0 1 6 := by
    funext k
    match k with | 0 | 1 | _+2 => rfl
  simp only [lawAt, exactMembers, test, selected, selectedAt, criterion, atPair,
    lift, all, F.iff, imp, embed, rename, embed_rename, Formula.rename_comp, e]
  <;> rfl

def readCode (h : (lawAt A v d).lift.lift.lift ∈ Γ)
    (next : Der (n+4) m (readAt A v d :: Γ)) : Der (n+4) m Γ := by
  rw [readLaw] at h
  apply Der.useAll (Nat.succ_pos _) h
  change Der _ _ (((mem 0 3).iff (conj (mem 0 (d+4))
    (((selectedAt A v).rename (ZF.up Nat.succ)).inst 0))) :: Γ)
  rw [Der.cancel]
  exact next

end TimeTravelZF.Aux.Relation
