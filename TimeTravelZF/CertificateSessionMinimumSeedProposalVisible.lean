import TimeTravelZF.CertificateSessionMinimumSeedProposalBank
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared.Visible
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic Dynamic.Session
variable {n m : Nat} {S T : Slot 2}
variable {A B : Slot 2 → Formula n}
set_option maxHeartbeats 560000
set_option maxRecDepth 6500
set_option pp.maxSteps 160

def neg (a : Law A) : Law (fun S => (A S).neg) := impLaw a (fixedLaw .falsum)

def universal {P : Slot 2 → Formula (n+1)} (a : Law P) :
    Law (fun S => .all (P S)) := by
  refine a.map ?_
  intro S T _ e σ
  have z := congrArg TimeTravelZF.Arithmetic.Certificate.bind (e (extend σ))
  simp only [Slot.form,Template.Encoding.form]
  exact z

def existential {P : Slot 2 → Formula (n+1)} (a : Law P) :
    Law (fun S => .ex (P S)) := by
  refine a.map ?_
  intro S T _ e σ
  have z := congrArg Maximal.existsCode (e (extend σ))
  simp only [Slot.form,Template.Encoding.form]
  exact z

def renameSlots (σ : Slots 2 m) (ρ : Fin n → Fin m) : Slots 2 n := fun d i => σ d (ρ i)

theorem underSlots (σ : Slots 2 m) (ρ : Fin n → Fin m) :
    renameSlots (extend σ) (Fin.cases 0 (fun i => (ρ i).succ)) = extend (renameSlots σ ρ) := by
  funext d i
  exact Fin.cases rfl (fun j => rfl) i

theorem renameExpr (S : Slot 2) (σ : Fin m → Term 2) (ρ : Fin n → Fin m) (x : Term n) :
    S.expr σ (x.rename ρ) = S.expr (fun i => σ (ρ i)) x := by
  induction x with
  | var => rfl
  | app f xs ih => simp only [Term.rename, Slot.expr, ih]

theorem renamed (S : Slot 2) (σ : Slots 2 m) (ρ : Fin n → Fin m) (x : Formula n) :
    S.form σ (x.rename ρ) = S.form (renameSlots σ ρ) x := by
  induction x generalizing m with
  | falsum => rfl
  | eq x y => exact congr (congrArg equals (renameExpr S (σ 0) ρ x)) (renameExpr S (σ 0) ρ y)
  | imp a b l r => exact congr (congrArg arrow (l σ ρ)) (r σ ρ)
  | conj a b l r => exact congr (congrArg Assembly.conj (l σ ρ)) (r σ ρ)
  | all a ih =>
    have h := ih (extend σ) (Fin.cases 0 (fun i => (ρ i).succ))
    rw [underSlots] at h
    exact congrArg TimeTravelZF.Arithmetic.Certificate.bind h
  | ex a ih =>
    have h := ih (extend σ) (Fin.cases 0 (fun i => (ρ i).succ))
    rw [underSlots] at h
    exact congrArg Maximal.existsCode h

def move (ρ : Fin n → Fin m) (a : Law A) : Law (fun S => (A S).rename ρ) := by
  refine a.map ?_
  intro S T _ e σ
  exact (renamed S σ ρ _).trans ((e _).trans (renamed T σ ρ _).symm)

def weak (a : Law A) : Law (fun S => (A S).weaken) := move Fin.succ a

def above {P : Slot 2 → Formula (n+1)} (v : Term n) (a : Law P) :
    Law (fun S => Register.above (P S) v) :=
  existential (conjLaw a (fixedLaw _))

def last {P : Slot 2 → Formula (n+1)} (a : Law P) : Law (fun S => Register.last (P S)) :=
  conjLaw a (neg (above _ (move (m := n+2) (n := n+1) (Fin.cases (motive := fun _ => Fin (n+2)) 0 (fun i => i.succ.succ)) a)))

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared.Visible
