import TimeTravelZF.CertificateAlignFrame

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

variable (S : Slot n)

def markedExpr (h : ∀ i, Proof Δ (.eq (xs i) (ys i))) (x : Term m) :
    Proof Δ (.eq (S.expr xs x) (S.expr ys x)) := by
  match x with
  | .var i => exact h i
  | .app f v =>
    exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (Slot.argsEq (xs := fun i => S.expr xs (v i)) (ys := fun i => S.expr ys (v i))
        (fun i => markedExpr h (v i)))))

def markedForm {m : Nat} {σ τ : Slots n m} (l : Stable Δ σ) (r : Stable Δ τ)
    (h : EqualAt Δ σ τ) (A : Formula m) :
    Proof Δ (.eq (S.form σ A) (S.form τ A)) := by
  match A with
  | .falsum => exact .refl _
  | .eq x y => exact pairMove 1 (markedExpr S h x) (markedExpr S h y)
  | .imp a b => exact pairMove 3 (markedForm l r h a) (markedForm l r h b)
  | .conj a b => exact pairMove 2 (markedForm l r h a) (markedForm l r h b)
  | .all a => exact mapTwo .nodeCode (.refl _) (markedForm l.push r.push (beneath l r h) a)
  | .ex a => exact mapTwo .nodeCode (.refl _) (markedForm l.push r.push (beneath l r h) a)

def specialize (good : S.Good Δ) (v : Admissible Δ σ w) (f : Fin j → Term m) (A : Formula j) :
    Proof Δ (.eq (S.form σ (A.subst f))
      (S.form (direct (fun i => S.expr (σ 0) (f i))) A)) := by
  rw [← S.plugForm]
  have p := S.plugOk good v f
  exact markedForm S p.stable (directValid (p.valid 0)).stable (fun _ => .refl _) _

end TimeTravelZF.Arithmetic.Certificate.Template.Alignment
