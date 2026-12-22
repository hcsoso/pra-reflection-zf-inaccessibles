import TimeTravelZF.CertificateSessionMinimumMajorantEqual

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Coding Program Stopping PRLogic PRA Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
variable {n m k : Nat}
set_option maxHeartbeats 4000000
set_option pp.maxSteps 260


namespace Equal
variable {f : Aux.F → Program k}

theorem comp (σ : Fin m → Term n) {fs : Aux.F → Arguments m k}
    (hf : Priced f) (hs : Below (fun A => args (fs A))) :
    Equal (fun A => .app (.comp (f A) (fs A)) σ)
      (fun A => .app (f A) (argumentTerms σ (fs A))) := by
  have h : Priced (fun A => .comp (f A) (fs A)) :=
    (Below.constant 3).join ((Below.constant k).join (hf.join hs))
  have src := Below.app (xs := fun _ => σ) h (fun _ => .constant _)
  have termAt {j : Nat} (g : Aux.F → Arguments m j) (hg : Below (fun A => args (g A))) :
      ∀ i, Small (fun A => argumentTerms σ (g A) i) := by
    induction j with
    | zero => exact fun i => Fin.elim0 i
    | succ j ih =>
      let a : Arguments m (j+1) → Program m := fun | .cons x _ => x
      let b : Arguments m (j+1) → Arguments m j := fun | .cons _ xs => xs
      have u : Priced (fun A => a (g A)) := hg.congr (fun A => by
        dsimp only
        cases g A
        exact Nat.le_of_lt left)
      have v : Below (fun A => args (b (g A))) := hg.congr (fun A => by
        cases g A
        exact Nat.le_of_lt right)
      refine Fin.cases ?_ (fun i => ?_)
      · have e : (fun A => argumentTerms σ (g A) 0) = fun A => Term.app (a (g A)) σ := by
          funext A; cases g A; rfl
        rw [e]; exact Below.app (xs := fun _ => σ) u (fun _ => .constant _)
      · have e : (fun A => argumentTerms σ (g A) i.succ) =
            fun A => argumentTerms σ (b (g A)) i := by funext A; cases g A; rfl
        rw [e]; exact ih _ v i
  have dst := Below.app (xs := fun A => argumentTerms σ (fs A)) hf (termAt fs hs)
  exact ⟨src,dst,fun A => .equation (.comp (f A) (fs A) σ),
    Below.annotate (Γ := fun _ => []) (.constant _) (src.pair dst) 8 (.constant 2)⟩

theorem binary (f : Program 2) {x y a b : Aux.F → Term n} (p : Equal x a) (q : Equal y b) :
    Equal (fun A => .binary f (x A) (y A)) (fun A => .binary f (a A) (b A)) := by
  let u := fun A => (Fin.cases (x A) (Fin.cases (y A) Fin.elim0) : Fin 2 → Term n)
  let v := fun A => (Fin.cases (a A) (Fin.cases (b A) Fin.elim0) : Fin 2 → Term n)
  have h := Below.app (f := fun _ => f) (xs := u) (.constant _)
    (Fin.cases p.src (Fin.cases q.src (fun i => Fin.elim0 i)))
  exact replace (u := u) (v := v) (f := fun _ => f) (.constant _) (refl h)
    (Fin.cases p (Fin.cases q (fun i => Fin.elim0 i)))

end Equal

structure Reads (σ : Fin m → Term n) (f : Aux.F → Program m) (x : Aux.F → Term n) : Prop where
  price : Priced f
  out : Equal (fun A => .app (f A) σ) x

namespace Reads
variable {σ : Fin m → Term n} {f g h : Aux.F → Program m} {x y z : Aux.F → Term n}

theorem fixed {u : Program m} {t : Term n} (p : Proof [] (.eq (.app u σ) t)) :
    Reads σ (fun _ => u) (fun _ => t) := ⟨.constant _,.fixed p⟩

theorem binary (a : Program 2) (p : Reads σ f x) (q : Reads σ g y) :
    Reads σ (fun A => a.apply₂ (f A) (g A)) (fun A => .binary a (x A) (y A)) := by
  let fs := fun A => Arguments.cons (f A) (.cons (g A) .nil)
  have u : Below (fun A => args (fs A)) := p.price.join (q.price.join (.constant 0))
  have h := Equal.comp (f := fun _ => a) σ (.constant _) u
  let v := fun A => (Fin.cases (x A) (Fin.cases (y A) Fin.elim0) : Fin 2 → Term n)
  exact ⟨(Below.constant 3).join ((Below.constant 2).join ((Below.constant _).join u)),
    Equal.replace (f := fun _ => a) (v := v) (.constant _) h
      (Fin.cases p.out (Fin.cases q.out (fun i => Fin.elim0 i)))⟩

theorem ternary (a : Program 3) (p : Reads σ f x) (q : Reads σ g y) (r : Reads σ h z) :
    Reads σ (fun A => a.apply₃ (f A) (g A) (h A))
      (fun A => .ternary a (x A) (y A) (z A)) := by
  let fs := fun A => Arguments.cons (f A) (.cons (g A) (.cons (h A) .nil))
  have u : Below (fun A => args (fs A)) := p.price.join (q.price.join (r.price.join (.constant 0)))
  have j := Equal.comp (f := fun _ => a) σ (.constant _) u
  let v := fun A => (Fin.cases (x A) (Fin.cases (y A) (Fin.cases (z A) Fin.elim0)) : Fin 3 → Term n)
  exact ⟨(Below.constant 3).join ((Below.constant 3).join ((Below.constant _).join u)),
    Equal.replace (f := fun _ => a) (v := v) (.constant _) j
      (Fin.cases p.out (Fin.cases q.out (Fin.cases r.out (fun i => Fin.elim0 i))))⟩

end Reads
end TimeTravelZF.Arithmetic.Certificate.Majorant
