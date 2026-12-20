import TimeTravelZF.CertificatePolicyGates

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Gates
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n m : Nat} {Δ : List (Formula n)} {x y z : Term n} {σ : Fin m → Term n}
variable {u v p : Program m}
open ArithmeticRow
variable {w : Term n} {slot : Slot 2}

def chooseSchema : Formula 4 := chooseLaw (.var 0) (.var 1) (.var 2) (.var 3)
def equalSchema : Formula 3 := equalLaw (.var 0) (.var 1) (.var 2)

theorem chooseBound : Slot.formulaPeak chooseSchema < 4 := by decide
theorem equalBound : Slot.formulaPeak equalSchema < 4 := by decide

def choose (gt : 3 < slot.arity) (h : ArithmeticRow Δ (.eq w (select x y z))) :
    Procedure slot Δ (.conj (.imp (.eq x .one) (.eq w y))
      (.imp (Formula.eq x .one).neg (.eq w z))) := by
  let f : Fin 4 → Term n := Fin.cases x (Fin.cases y (Fin.cases z (Fin.cases w Fin.elim0)))
  have a : Procedure slot Δ (chooseSchema.subst f) :=
    .fixed f (chooseProof _ _ _ _) (Nat.lt_of_lt_of_le chooseBound gt)
  apply Procedure.impElim _ (.small gt h)
  simp only [chooseSchema,chooseLaw,Formula.neg,Formula.subst,select,Term.subst_ternary,
    Term.subst_binary,Term.subst_one,Term.subst,show Term.numeral (n := 4) 2 =
      Term.unary .succ .one from rfl,Term.subst_unary] at a
  exact a

def equal (gt : 3 < slot.arity) (h : ArithmeticRow Δ (.eq w (same x y))) :
    Procedure slot Δ (.conj (.imp (.eq x y) (.eq w .one)) (.imp (.eq w .one) (.eq x y))) := by
  let f : Fin 3 → Term n := Fin.cases x (Fin.cases y (Fin.cases w Fin.elim0))
  have a : Procedure slot Δ (equalSchema.subst f) :=
    .fixed f (equalProof _ _ _) (Nat.lt_of_lt_of_le equalBound gt)
  apply Procedure.impElim _ (.small gt h)
  simp only [equalSchema,equalLaw,Formula.subst,same,Term.subst_ternary,
    Term.subst_binary,Term.subst_one,Term.subst_zero,Term.subst] at a
  exact a

end TimeTravelZF.Arithmetic.Certificate.Parameter.Gates
