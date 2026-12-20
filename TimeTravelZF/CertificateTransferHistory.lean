import TimeTravelZF.CertificateTransferAxiom

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Standard
open Program PRLogic PRA Scan Assembly Walk
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend expr)
open HistoryInduction (Language Family member more instanceFor)
variable {m : Nat} {Δ : List (Formula 2)} {w g a : Term 2} {σ : Slots 2 m}
variable {L : Language}

/-- A permanent hypothesis guarantees that the nonempty-context generalization
rule applies at every depth, including when the source proof has no premises. -/
structure Populated (G : Ambient Δ w) where
  first : Nat → Term 2
  rest : Nat → Term 2
  eqn : ∀ d, Proof Δ (.eq (G.tail d) (cons (first d) (rest d)))

variable {G : Ambient Δ w}
def Populated.up (u : Populated G) : Populated G.up :=
  ⟨fun d => u.first (d+1),fun d => u.rest (d+1),fun d => u.eqn (d+1)⟩

def populated (G : Ambient Δ w) (h : Proof Δ (well w a)) : Populated (G.push h) :=
  ⟨fun d => Nat.repeat raisedGoal d a,G.tail,fun _ => .refl _⟩

def universal (v : Admissible Δ σ w) (u : Populated G) (Γ : List (Formula m))
    {B : Formula (m+1)}
    (r : HistoryRow L Δ (.unary .succ w)
      ((language 2).stack (extend σ) (G.up.tail 0) (Γ.map Formula.weaken)) (form (extend σ) B)) :
    HistoryRow L Δ w ((language 2).stack σ (G.tail 0) Γ) (form σ (.all B)) := by
  have ctx := (scope Δ).env (m := m) (w := w)
    (e := (show (language 2).E m from σ)) (show (scope Δ).Valid (m := m) σ w from v) (G.valid 0) Γ
  let child := r.context ((binders Δ).shift (m := m) (w := w)
    (e := (show (language 2).E m from σ)) (show (scope Δ).Valid (m := m) σ w from v) G Γ)
  cases Γ with
  | nil =>
    have e := u.eqn 0
    have h := (mapTwo Context.valid e.symmEq (.refl _)).eqTrans ctx
    exact (HistoryRow.general h (child.context (mapOne Shift.liftContext e))).context e.symmEq
  | cons A Γ => exact HistoryRow.general ctx child

def transferTI {m : Nat} {σ : Slots 2 m} {w : Term 2} {G : Ambient Δ w}
    (v : Admissible Δ σ w) (u : Populated G) {Γ : List (Formula m)} {A : Formula m}
    (h : HistoryInduction.Proof L Γ A) :
    HistoryRow L Δ w ((language 2).stack σ (G.tail 0) Γ) (form σ A) := by
  match h with
  | .arithmetic p => exact (reuse v G p).history L
  | .ti D =>
    have ctx := (scope Δ).env (m := m) (w := w) (e := (show (language 2).E m from σ))
      (show (scope Δ).Valid (m := m) σ w from v) (G.valid 0) Γ
    exact inductionRow v ctx L D
  | .impIntro p => exact (transferTI v u p).discharge
  | .mp p q => exact HistoryRow.apply (transferTI v u p) (transferTI v u q)
  | .allIntro p => exact universal v u Γ (transferTI v.up u.up p)

end TimeTravelZF.Arithmetic.Certificate.Template.Standard
