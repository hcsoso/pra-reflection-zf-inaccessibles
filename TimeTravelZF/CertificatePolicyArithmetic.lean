import TimeTravelZF.CertificatePolicyLaunchRows

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ArithmeticRow
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n m : Nat} {Δ : List (Formula n)} {x y z : Term n} {σ : Fin m → Term n}
variable {u v p : Program m}

def unary (f : Program 1) (h : ArithmeticRow Δ (.eq x y)) :
    ArithmeticRow Δ (.eq (.unary f x) (.unary f y)) :=
  ⟨mapOne f h.raw,fun d lt => Slot.mapOneSafe f (h.valid d lt)⟩

def replace (D : Formula (n+1)) (h : ArithmeticRow Δ (.eq x y))
    (p : ArithmeticRow Δ (D.instantiate x)) : ArithmeticRow Δ (D.instantiate y) :=
  ⟨.replace D h.raw p.raw,fun d lt => ⟨h.valid d lt,p.valid d lt⟩⟩

def evalUnary (σ : Fin 1 → Term n) (t : Term 1) :
    ArithmeticRow Δ (.eq (.app (Inputs.Test.term t) σ) (t.subst σ)) := by
  match t with
  | .var i => exact project σ i
  | .app f args =>
    let ps := fun i => Inputs.Test.term (args i)
    have h (i) : ArithmeticRow Δ (.eq (argumentTerms σ (Inputs.Test.pack ps) i)
        ((args i).subst σ)) := by
      rw [Inputs.Test.unpack]
      exact evalUnary σ (args i)
    refine ⟨Proof.replaceArgs (f := f) (xs := argumentTerms σ (Inputs.Test.pack ps))
      (ys := fun i => (args i).subst σ) (.equation (.comp _ _ σ)) (fun i => (h i).raw), ?_⟩
    intro d lt
    apply Slot.Replacement.safeReplace
    · exact fun e => (by decide : (1 : Nat) ≠ 3) e.1
    · exact fun i => (h i).valid d lt

end TimeTravelZF.Arithmetic.Certificate.Parameter.ArithmeticRow

namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Procedure
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)} {x y z a b : Term n} {slot : Slot 2}

def chainEq (gt : 3 < slot.arity) (p : Procedure slot Δ (.eq x y))
    (q : Procedure slot Δ (.eq y z)) : Procedure slot Δ (.eq x z) :=
  .impElim (.impElim (.small gt (.impIntro (.impIntro (ArithmeticRow.eqTrans
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))) p) q

def unary (gt : 3 < slot.arity) (f : Program 1) (p : Procedure slot Δ (.eq x y)) :
    Procedure slot Δ (.eq (.unary f x) (.unary f y)) :=
  .impElim (.small gt (.impIntro (.unary f (.logical (.premise .zero))))) p

def binary (gt : 3 < slot.arity) (f : Program 2) (p : Procedure slot Δ (.eq x y))
    (q : Procedure slot Δ (.eq a b)) :
    Procedure slot Δ (.eq (.binary f x a) (.binary f y b)) :=
  .impElim (.impElim (.small gt (.impIntro (.impIntro (.binary f
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))) p) q

def bound (gt : 3 < slot.arity) (p : Procedure slot Δ (.eq x y))
    (q : Procedure slot Δ (.eq a b)) (h : Procedure slot Δ (Internal.lower x a)) :
    Procedure slot Δ (Internal.lower y b) :=
  chainEq gt (symm gt (binary gt .add q (binary gt .sub p q))) (chainEq gt h p)
end TimeTravelZF.Arithmetic.Certificate.Parameter.Procedure
