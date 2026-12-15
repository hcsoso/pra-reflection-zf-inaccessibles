import TimeTravelZF.AuxCollection

/-! Assemble the source translation from the independently constructed
logical rules and the derivations of individual axiom families. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open ZF ZF.Bisimulation ZF.ObjectTranslation

structure Obligations where
  infinity : AxiomProof .infinity
  replacement : ∀ k A, Formula.Scoped (k+2) A → AxiomProof (.replacement k A)

def interpreter (P : Obligations) : Interpretation templates Target where
  toRules := transportRules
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
    | regularity => exact Foundation.regularity h
    | separation k A => exact Selection.separation sc h
    | replacement k A => exact P.replacement k A sc h
  clash := fun {_ _ A} a b => Der.clash (A := F.embed A) (mapped a) (mapped b)
  cut := fun {_ _ _} sc l r => Der.cut (F.embed_fits sc 0) l r
  fresh := by
    intro n Γ d
    unfold Target at d
    rw [shiftContext] at d
    exact Der.fresh d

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
