import TimeTravelZF.CertificatePolicyBounded

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter
open Program PRLogic PRA Scan Assembly Template
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template.Standard (Admissible Populated)
variable {n m j : Nat} {Γ : List (Formula m)} {A B : Formula m}
variable {slot : Slot 2} {Δ : List (Formula 2)} {w : Term 2} {σ : Slots 2 m}


namespace Procedure

def eliminate {D : Formula (m+1)} (p : Procedure slot Γ (.ex D))
    (q : Procedure slot (D :: Γ.map Formula.weaken) A.weaken) : Procedure slot Γ A where
  run {_Δ w σ} ok v G :=
    (slot.binders ok).eliminate (e := (show slot.language.E m from σ))
      (show (slot.scope ok).Valid (m := m) σ w from v) G (p.run ok v G) (q.run ok v.up G.up)

def introduce (gt : 3 < slot.arity) {D : Formula (m+1)} (t : Term m)
    (p : Procedure slot Γ (D.instantiate t)) : Procedure slot Γ (.ex D) :=
  .impElim (.small gt (.impIntro (.exIntro t (.logical (.premise .zero))))) p

open TreeScan

def chain (x y z : Term m) :=
  Formula.imp (Internal.lower x (.unary .succ y))
    (.imp (Internal.lower y z) (Internal.lower x (.unary .succ z)))

def chainSchema : Formula 3 := chain (.var 0) (.var 1) (.var 2)

def chainProof : Proof [] chainSchema :=
  .impIntro (.impIntro (extendBound (.logical (.premise (.succ .zero)))
    (incBound (.logical (.premise .zero)))))

theorem chainSmall : Slot.formulaPeak chainSchema < 4 := by decide

def shiftBound (gt : 3 < slot.arity) (x y z : Term m) : Procedure slot Γ (chain x y z) := by
  let f : Fin 3 → Term m := Fin.cases x (Fin.cases y (Fin.cases z Fin.elim0))
  have d : Procedure slot Γ (chainSchema.subst f) :=
    .fixed f chainProof (Nat.lt_of_lt_of_le chainSmall gt)
  simp only [chainSchema,chain,Formula.subst,Internal.lower,Term.subst_binary,Term.subst_unary,
    Term.subst] at d
  exact d
end Procedure
end TimeTravelZF.Arithmetic.Certificate.Parameter
