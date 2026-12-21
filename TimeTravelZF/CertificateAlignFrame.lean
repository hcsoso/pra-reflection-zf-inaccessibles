import TimeTravelZF.CertificateReplyComparison

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Alignment
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Parameter (Slot)
open Pattern (Slots extend)
open Standard (Admissible Stable)
open ClaimCode.Path.ArithmeticRead (direct directValid)
variable {n m j : Nat} {Δ : List (Formula n)} {w g : Term n}
variable {σ τ : Slots n m} {xs ys : Fin m → Term n}
set_option maxHeartbeats 1800000

def EqualAt (Δ : List (Formula n)) (σ τ : Slots n m) :=
  ∀ i, Proof Δ (.eq (σ 0 i) (τ 0 i))

def beneath (l : Stable Δ σ) (r : Stable Δ τ) (h : EqualAt Δ σ τ) :
    EqualAt Δ (extend σ) (extend τ) := by
  intro i
  refine Fin.cases (.refl _) (fun k => ?_) i
  exact (l.shift 0 0 (Nat.le_refl _) k).symmEq.eqTrans
    ((Root.congr .shift .zero (h k)).eqTrans (r.shift 0 0 (Nat.le_refl _) k))

def expr (h : ∀ i, Proof Δ (.eq (xs i) (ys i))) (x : Term m) :
    Proof Δ (.eq (Pattern.expr xs x) (Pattern.expr ys x)) := by
  match x with
  | .var i => exact h i
  | .app f v =>
    exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (Slot.argsEq (xs := fun i => Pattern.expr xs (v i)) (ys := fun i => Pattern.expr ys (v i))
        (fun i => expr h (v i)))))

def form {m : Nat} {σ τ : Slots n m} (l : Stable Δ σ) (r : Stable Δ τ)
    (h : EqualAt Δ σ τ) (A : Formula m) :
    Proof Δ (.eq (Pattern.form σ A) (Pattern.form τ A)) := by
  match A with
  | .falsum => exact .refl _
  | .eq x y => exact pairMove 1 (expr h x) (expr h y)
  | .imp a b => exact pairMove 3 (form l r h a) (form l r h b)
  | .conj a b => exact pairMove 2 (form l r h a) (form l r h b)
  | .all a => exact mapTwo .nodeCode (.refl _) (form l.push r.push (beneath l r h) a)
  | .ex a => exact mapTwo .nodeCode (.refl _) (form l.push r.push (beneath l r h) a)

def flatten (v : Admissible Δ σ w) (A : Formula m) :
    Proof Δ (.eq (Pattern.form σ A) (Pattern.form (direct (σ 0)) A)) :=
  form v.stable (directValid (v.valid 0)).stable (fun _ => .refl _) A

end TimeTravelZF.Arithmetic.Certificate.Template.Alignment
