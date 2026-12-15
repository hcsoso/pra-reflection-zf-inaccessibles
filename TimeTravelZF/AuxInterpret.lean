import TimeTravelZF.InterpretedPowerSet
import TimeTravelZF.InterpretScript
import TimeTravelZF.Bisimulation

/-! Atomic transport in the source interpretation. The remaining obligations
are derivations for the translated set axioms. -/

set_option autoImplicit false

namespace TimeTravelZF.Aux
open ZF ZF.Bisimulation ZF.ObjectTranslation

def Target (n : Nat) (Γ : Context) := Der n 0 (Γ.map F.embed)

def AxiomProof (I : AxiomInstance) :=
  ∀ {n : Nat} {Γ : Context}, (templates.translate I.formula).neg ∈ Γ → Target n Γ

structure Obligations where
  infinity : AxiomProof .infinity
  regularity : AxiomProof .regularity
  separation : ∀ k A, Formula.Scoped (k+1) A → AxiomProof (.separation k A)
  replacement : ∀ k A, Formula.Scoped (k+2) A → AxiomProof (.replacement k A)

private theorem shift (Γ : Context) :
    (Γ.map Formula.lift).map F.embed = (Γ.map F.embed).map F.lift := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih => simp only [List.map_cons, Formula.lift, F.lift, F.embed_rename, ih]

private theorem mapped {A : Formula} {Γ : Context} (h : A ∈ Γ) :
    F.embed A ∈ Γ.map F.embed := List.mem_map_of_mem h

private def normalize {n i j : Nat} {Γ : Context} {Δ : Ctx}
    (hi : i < n) (hj : j < n) (e : templates.Related Γ i j)
    (sub : ∀ A ∈ Γ.map F.embed, A ∈ Δ)
    (next : Der n 0 (sameAt i j :: Δ)) : Der n 0 Δ := by
  refine Der.assertSame hi hj ?_ next
  by_cases ident : i = j
  · subst j
    exact Der.sameRefl hi (List.mem_cons_self ..)
  by_cases forward : atom same i j ∈ Γ
  · exact Der.clash (A := sameAt i j) (List.mem_cons_of_mem _ (sub _ (mapped forward)))
      (List.mem_cons_self ..)
  have rev : atom same j i ∈ Γ := (e.resolve_left ident).resolve_left forward
  exact Der.sameSymm hj hi (List.mem_cons_of_mem _ (sub _ (mapped rev))) (List.mem_cons_self ..)

def interpreter (P : Obligations) : Interpretation templates Target where
  atomic := by
    intro n Γ D i j k l kind hi hj hk hl e₁ e₂ pos neg
    unfold Target
    apply normalize hk hi e₁.symm (fun _ h => h)
    apply normalize hj hl e₂ (fun _ h => List.mem_cons_of_mem _ h)
    by_cases h : D = same
    · subst D
      exact Der.sameCongr hi hj hk hl
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mapped pos)))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mapped neg)))
    · have hb : D = belongs := kind.resolve_left h
      subst D
      exact Der.belongsCongr hi hj hk hl
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mapped pos)))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mapped neg)))
  refl := fun {_ _ i} hi h => Der.sameRefl (i := i) hi (mapped h)
  axiomCase := by
    intro n Γ I sc h
    cases I with
    | extensionality => exact Agreement.extensionality (mapped h)
    | empty => exact Interpreted.empty (mapped h)
    | pairing => exact Interpreted.pairing (mapped h)
    | union => exact Union.union (mapped h)
    | powerSet => exact Power.powerSet (mapped h)
    | infinity => exact P.infinity h
    | regularity => exact P.regularity h
    | separation k A => exact P.separation k A sc h
    | replacement k A => exact P.replacement k A sc h
  clash := fun {_ _ A} a b => Der.clash (A := F.embed A) (mapped a) (mapped b)
  cut := fun {_ _ _} sc l r => Der.cut (F.embed_fits sc 0) l r
  doubleNeg := fun {_ _ A} h d => Der.doubleNeg (A := F.embed A) (mapped h) d
  unpack := fun {_ _ A B} h d => Der.unpack (A := F.embed A) (B := F.embed B) (mapped h) d
  split := fun {_ _ A B} h l r => Der.split (A := F.embed A) (B := F.embed B) (mapped h) l r
  fresh := by
    intro n Γ d
    unfold Target at d
    rw [shift] at d
    exact Der.fresh d
  witness := by
    intro n Γ A h d
    unfold Target at d
    rw [List.map_cons, shift] at d
    exact Der.witness (A := F.embed A) (mapped h) d
  instanceAt := by
    intro n Γ A i hi h d
    refine Der.instanceAt (A := F.embed A) hi (mapped h) ?_
    rw [F.inst, F.embed_rename]
    exact d

def refute (P : Obligations) (d : Script) (h : d.contradiction = true) :
    Der 0 0 [] :=
  interpret (interpreter P) d (n := 0) (Γ := []) h (by simp [Script.ScopedContext])

def translateProof (P : Obligations) (d : Script) (A : Formula) (h : d.proves A = true) :
    Der 0 0 [(F.embed (templates.translate A)).neg] := by
  simp only [Script.proves, Bool.and_eq_true, decide_eq_true_eq] at h
  have ctx : Script.ScopedContext 0 [A.neg] := by
    intro B hb
    obtain rfl := List.mem_singleton.mp hb
    exact h.1
  exact interpret (interpreter P) d h.2 ctx

end TimeTravelZF.Aux
