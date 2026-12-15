import TimeTravelZF.AuxPairs
import TimeTravelZF.InterpretScript
import TimeTravelZF.Bisimulation

/-! Instantiate the structural part of the source translation. The three
remaining obligations require actual derivations, not model-theoretic
implications. Each applies to the fixed formulas from Bisimulation. -/

set_option autoImplicit false

namespace TimeTravelZF.Aux
open ZF ZF.Bisimulation ZF.ObjectTranslation

def Target (n : Nat) (Γ : Context) := Der n 0 (Γ.map F.embed)

structure Obligations where
  atomic : ∀ {n Γ D i j k l}, (D = same ∨ D = belongs) →
    i < n → j < n → k < n → l < n → templates.Related Γ i k → templates.Related Γ j l →
    atom D i j ∈ Γ → (atom D k l).neg ∈ Γ → Target n Γ
  refl : ∀ {n Γ i}, i < n → (atom same i i).neg ∈ Γ → Target n Γ
  axiomCase : ∀ {n Γ} (I : AxiomInstance), I.WellScoped →
    (templates.translate I.formula).neg ∈ Γ → Target n Γ

private theorem shift (Γ : Context) :
    (Γ.map Formula.lift).map F.embed = (Γ.map F.embed).map F.lift := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih => simp only [List.map_cons, Formula.lift, F.lift, F.embed_rename, ih]

private theorem mapped {A : Formula} {Γ : Context} (h : A ∈ Γ) :
    F.embed A ∈ Γ.map F.embed := List.mem_map_of_mem h

def interpreter (P : Obligations) : Interpretation templates Target where
  atomic := P.atomic
  refl := P.refl
  axiomCase := P.axiomCase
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
