import TimeTravelZF.BookSubstitution

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Eval
open Source.Quote Library.Encode
variable {w a b c d : Term n}
variable {Γ H : Ctx} {ρ τ : Nat → Term n} {A : F}

def Equations.keep (h : Equations Δ Γ ρ) (inc : ∀ A ∈ H, A ∈ Γ) : Equations Δ H ρ :=
  fun a b hit => h a b (inc _ hit)

def Equations.extend (h : Equations Δ Γ ρ)
    (head : ∀ a b, F.numEq a b = A → Proof Δ (.eq (interpret ρ a) (interpret ρ b))) :
    Equations Δ (A :: Γ) ρ := by
  intro a b hit
  if same : F.numEq a b = A then exact head a b same
  else exact h a b ((List.mem_cons.mp hit).resolve_left same)

def Equations.deny (h : Equations Δ Γ ρ) (A : F) : Equations Δ (A.neg :: Γ) ρ :=
  h.extend (fun _ _ eq => False.elim (by cases eq))

def Equations.rename (h : Equations Δ Γ ρ) (σ : Nat → Nat)
    (same : ∀ t, Proof Δ (.eq (interpret τ t) (interpret ρ t))) :
    Equations Δ (Γ.map (F.rename σ)) τ := by
  intro a b hit
  have old : F.numEq a b ∈ Γ := by
    obtain ⟨B,hb,e⟩ := List.mem_map.mp hit
    cases B <;> simp only [F.rename] at e <;> cases e
    exact hb
  exact (same a).eqTrans ((h a b old).eqTrans (same b).symmEq)

def Equations.substitute {Γ : Ctx} (h : Equations Δ Γ ρ) (σ : Nat → Num)
    (same : ∀ t, Proof Δ (.eq (interpret τ (subTerm σ t)) (interpret ρ t))) :
    Equations Δ (Γ.map (F.substN σ)) τ := by
  intro a b hit
  match Γ with
  | [] => exact False.elim (List.not_mem_nil hit)
  | B :: L =>
    if eq : F.numEq a b = F.substN σ B then
      cases B <;> simp only [F.substN] at eq <;> cases eq
      exact (same _).eqTrans ((h _ _ (List.mem_cons_self ..)).eqTrans (same _).symmEq)
    else
      exact substitute (Γ := L) (fun t u k => h t u (List.mem_cons_of_mem B k)) σ same a b
        ((List.mem_cons.mp hit).resolve_left eq)
termination_by structural Γ

def Equations.objectTail (h : Equations Δ Γ (frame w)) (v : Term n) :
    Equations Δ (Γ.map F.lift) (frame (Env.extended false w v)) :=
  h.rename Nat.succ (object w v)

def Equations.numberTail (h : Equations Δ Γ (frame w)) (v : Term n) :
    Equations Δ (Γ.map F.liftN) (frame (Env.extended true w v)) :=
  h.substitute nextVar (shift w v)

def Equations.instanceBody (h : Equations Δ Γ (frame w)) (t u v : Num)
    (eq : Proof Δ (.eq a (.binary numberAt w (val (num v)))))
    (hit : (F.numEq t u).instN v ∈ Γ) :
    Proof Δ (.eq (interpret (frame (Env.extended true w a)) t)
      (interpret (frame (Env.extended true w a)) u)) :=
  (instantiate t v eq).symmEq.eqTrans
    ((h (subTerm (ZF.push v Signed.Term.var) t) (subTerm (ZF.push v Signed.Term.var) u) hit).eqTrans
      (instantiate u v eq))
end Eval
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
