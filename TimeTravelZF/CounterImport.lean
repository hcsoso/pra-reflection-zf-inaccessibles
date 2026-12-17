import TimeTravelZF.CounterRecipe
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Template
open Rename
variable {m : Nat} {ρ u v : Rename.Slots n} {g b q r k : Term n}

open Pattern (ofZF)

theorem ofRename (A : ZF.Formula) (σ : Nat → Nat) :
    ofZF (A.rename σ) = (ofZF A).rename σ := by
  induction A generalizing σ <;> simp only [ZF.Formula.rename,ofZF,Pattern.rename, *]

theorem ofLift (Γ : ZF.Context) :
    (Γ.map ZF.Formula.lift).map ofZF = (Γ.map ofZF).map Pattern.lift := by
  simp only [List.map_map, Pattern.lift]
  exact congrArg (fun f => Γ.map f) (funext (fun A => ofRename A Nat.succ))

theorem image {Γ : ZF.Context} {A : ZF.Formula} (h : A ∈ Γ) : ofZF A ∈ Γ.map ofZF :=
  List.mem_map_of_mem h

/-- Any fixed checked script can run in a larger context, with its
free variables assigned to arbitrary available object slots. -/
def fromChecked {m : Nat} {Γ : ZF.Context} (D : ZF.Script)
    (ok : D.check m Γ = true) : Derives m (Γ.map ofZF) := by
  match D with
  | .clash A =>
    simp only [ZF.Script.check,decide_eq_true_eq] at ok
    exact .clash (ofZF A) (image ok.1) (image ok.2)
  | .refl i =>
    simp only [ZF.Script.check,decide_eq_true_eq] at ok
    exact .refl i (image ok)
  | .replace i j A =>
    simp only [ZF.Script.check,decide_eq_true_eq] at ok
    refine .replace i j (ofZF A) ?_ (image ok.2.1) ?_ ?_
    · rw [Pattern.ofZF_width]; exact ok.1
    · rw [Pattern.plug,← ofRename]; exact image ok.2.2.1
    · rw [Pattern.plug,← ofRename]; exact image ok.2.2.2
  | .ax I =>
    simp only [ZF.Script.check,decide_eq_true_eq] at ok
    exact .ax I ok.1 (image ok.2)
  | .arbitrary sub =>
    simp only [ZF.Script.check] at ok
    refine .arbitrary ?_
    rw [← ofLift]
    exact fromChecked sub ok
  | .unpack A B sub =>
    simp only [ZF.Script.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .unpack (ofZF A) (ofZF B) (image ok.1) (fromChecked sub ok.2)
  | .split A B l r =>
    simp only [ZF.Script.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .split (ofZF A) (ofZF B) (image ok.1.1) (fromChecked l ok.1.2) (fromChecked r ok.2)
  | .witness A sub =>
    simp only [ZF.Script.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine .witness (ofZF A) (image ok.1) ?_
    rw [← ofLift]
    exact fromChecked sub ok.2
  | .instanceAt A i sub =>
    simp only [ZF.Script.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine .instanceAt (ofZF A) i ok.1.1 (image ok.1.2) ?_
    rw [Pattern.plug,← ofRename]
    exact fromChecked sub ok.2
  | .doubleNeg A sub =>
    simp only [ZF.Script.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .doubleNeg (ofZF A) (image ok.1) (fromChecked sub ok.2)
  | .cut A l r =>
    simp only [ZF.Script.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine .cut (ofZF A) ?_ (fromChecked l ok.1.2) (fromChecked r ok.2)
    rw [Pattern.ofZF_width]
    exact ok.1.1
termination_by structural D

def importScript {Γ : ZF.Context} (D : ZF.Script) (ok : D.check m Γ = true)
    (ρ v : Rename.Slots n) : Recipe ρ v m (Γ.map ofZF) :=
  (fromChecked D ok).compile ρ v

end Template

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
