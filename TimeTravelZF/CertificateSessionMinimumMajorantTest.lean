import TimeTravelZF.CertificateSessionMinimumMajorantSpecialize

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Coding Program Stopping PRLogic PRA Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
variable {n m k : Nat}
set_option maxHeartbeats 4000000
set_option pp.maxSteps 260

namespace GateTest
def iteLt (x y a b : Term n) := Term.ternary .ifZero (.binary .sub y x) b a

def eq (x y : Term n) :=
  iteLt x y (.numeral 0) (iteLt y x (.numeral 0) (.numeral 1))

def meet (x y : Term n) :=
  iteLt x (.numeral 1) (.numeral 0) (iteLt x (.numeral 2) y (.numeral 0))

def accepted (x : Fin 8 → Term n) :=
  meet (eq (x 0) (x 1)) (meet (eq (x 2) (x 3)) (meet (eq (x 4) (x 5)) (eq (x 6) (x 7))))

def body (x : Fin 8 → Term n) :=
  Formula.conj (.eq (x 0) (x 1)) (.conj (.eq (x 2) (x 3)) (.conj (.eq (x 4) (x 5)) (.eq (x 6) (x 7))))

variable {σ : Fin m → Term n} {f g h k' : Aux.F → Program m} {x y z w : Aux.F → Term n}

theorem ltAt (p : Reads σ f x) (q : Reads σ g y) (r : Reads σ h z) (s : Reads σ k' w) :
    Reads σ (fun A => ifLt (f A) (g A) (h A) (k' A))
      (fun A => iteLt (x A) (y A) (z A) (w A)) :=
  .ternary .ifZero (.binary .sub q p) s r

theorem eqAt (p : Reads σ f x) (q : Reads σ g y) :
    Reads σ (fun A => equalP (f A) (g A)) (fun A => eq (x A) (y A)) :=
  ltAt p q (.fixed (numeralEquation σ 0))
    (ltAt q p (.fixed (numeralEquation σ 0)) (.fixed (numeralEquation σ 1)))

theorem meetAt (p : Reads σ f x) (q : Reads σ g y) :
    Reads σ (fun A => andP (f A) (g A)) (fun A => meet (x A) (y A)) :=
  ltAt p (.fixed (numeralEquation σ 1)) (.fixed (numeralEquation σ 0))
    (ltAt p (.fixed (numeralEquation σ 2)) q (.fixed (numeralEquation σ 0)))

def law (x : Fin 8 → Term n) :=
  Formula.imp (.eq (accepted x) .one) (body x)

theorem valid : Nonempty (Proof [] (law Term.var)) := by
  let X := body (n := 8) Term.var
  have free : QuantifierFree X := by
    repeat' first | apply QuantifierFree.conj | exact .eq _ _
  have proj (i : Fin 8) : Reads (n := 8) Term.var (fun _ => .proj i) (fun _ => .var i) :=
    .fixed (.equation (.proj i _))
  have r : Reads Term.var (fun _ => Test.code X) (fun _ => accepted (n := 8) Term.var) :=
    meetAt (eqAt (proj 0) (proj 1)) (meetAt (eqAt (proj 2) (proj 3))
      (meetAt (eqAt (proj 4) (proj 5)) (eqAt (proj 6) (proj 7))))
  obtain ⟨p,_⟩ := r.out.cert
  let P := Formula.eq (accepted (n := 8) Term.var) .one
  have j : Proof [P] P := .logical (.premise .zero)
  have h := (Test.correct Term.var free).take ((PRA.under P (p (.eq 0 0))).eqTrans j)
  rw [Formula.subst_var] at h
  exact ⟨.impIntro h⟩

theorem exchange {t : Aux.F → Term n} {v : Aux.F → Fin 8 → Term n}
    (h : Equal t (fun A => accepted (v A))) (hv : ∀ i, Small (fun A => v A i)) :
    Der (fun A => .imp (.eq (t A) .one) (body (v A))) := by
  obtain ⟨p⟩ := valid
  have q := Der.fixed p hv
  have e (A : Aux.F) : (law Term.var).subst (v A) = law (v A) := by
    simp only [law,body,accepted,meet,eq,iteLt,Formula.subst,Term.subst_ternary,
      Term.subst_binary,Term.subst_one,Term.numeral,Term.subst_unary,Term.subst_zero,Term.subst]
  simp only [e] at q
  exact Der.exchange h.symm q (Der.formSub (body Term.var) hv)
    (Der.formSub (body Term.var) (σ := fun A i => rise (v A i)) (fun i => (hv i).liftTerm))

end GateTest
end TimeTravelZF.Arithmetic.Certificate.Majorant
