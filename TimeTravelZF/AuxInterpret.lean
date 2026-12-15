import TimeTravelZF.InterpretedInfinity
import TimeTravelZF.SetCodes

/-! Assemble the source translation from the independently constructed
logical rules and the derivations of individual axiom families. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open ZF ZF.Bisimulation ZF.ObjectTranslation

def interpreter : Interpretation templates Target where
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
    | infinity => exact Rows.infinity h
    | regularity => exact Foundation.regularity h
    | separation k A => exact Selection.separation sc h
    | replacement k A => exact Image.replacement sc h
  clash := fun {_ _ A} a b => Der.clash (A := F.embed A) (mapped a) (mapped b)
  cut := fun {_ _ _} sc l r => Der.cut (F.embed_fits sc 0) l r
  fresh := by
    intro n Γ d
    unfold Target at d
    rw [shiftContext] at d
    exact Der.fresh d

def refute (d : Script) (h : d.contradiction = true) :
    Der 0 0 [] :=
  interpret interpreter d (n := 0) (Γ := []) h (by simp [Script.ScopedContext])

def translateProof (d : Script) (A : Formula) (h : d.proves A = true) :
    Der 0 0 [(F.embed (templates.translate A)).neg] := by
  simp only [Script.proves, Bool.and_eq_true, decide_eq_true_eq] at h
  have ctx : Script.ScopedContext 0 [A.neg] := by
    intro B hb
    obtain rfl := List.mem_singleton.mp hb
    exact h.1
  exact interpret interpreter d h.2 ctx

/-- Decode the numerical input directly. No proof of an axiom family
is supplied by the caller. -/
def refuteCode (p : Nat) (h : ContradictionZF p = true) : Der 0 0 [] := by
  cases hp : Script.decode p with
  | none => simp [ContradictionZF, hp] at h
  | some d => exact refute d (by simpa [ContradictionZF, hp] using h)

def translateCode (p : Nat) (A : Formula) (h : PrfZF p A.code = true) :
    Der 0 0 [(F.embed (templates.translate A)).neg] := by
  cases hp : Script.decode p with
  | none => simp [PrfZF, hp] at h
  | some d => exact translateProof d A (by simpa [PrfZF, hp] using h)

/-- Total front end. Invalid inputs return none. -/
def compileCode (p : Nat) : Option (Der 0 0 []) :=
  if h : ContradictionZF p = true then some (refuteCode p h) else none

theorem compileCode_exact (p : Nat) : (compileCode p).isSome = ContradictionZF p := by
  unfold compileCode
  split <;> simp_all

end TimeTravelZF.Aux
