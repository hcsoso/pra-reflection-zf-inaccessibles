import TimeTravelZF.CertificateTarget

/-! The uniform target and the object-level deduction closing an open
certificate under the proof-checking hypothesis. The inputs are the
number of parameters and the signed formula code, in that order. -/
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform
open Program Stopping PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal

def scopeTest : Program 2 :=
  let a := ArityProgram.formulaArity.apply₁ (.proj 1 : Program 2)
  ifZero.apply₃ a (.zero 2)
    (ifLt a (succ.apply₁ (succ.apply₁ (.proj 0))) (constNat 2 1) (.zero 2))

theorem scopedIff (m e : Nat) : scopeTest.eval (two m e) = 1 ↔ Signed.FormArithAt m e = true := by
  have bound : (ArityProgram.formulaArity.apply₁ (.proj 1)).eval (two m e) =
      Signed.Arity.f e := ArityProgram.eval_formula e
  rw [scopeTest,app₃,eval_ifZero,eval_ifLt,bound,eval_constNat,← Signed.Arity.f_iff]
  change (if Signed.Arity.f e = 0 then 0 else if Signed.Arity.f e < m+2 then 1 else 0) = 1 ↔ _
  split <;> first | omega | split <;> omega

def admissible {n : Nat} (m e : Term n) := Formula.eq (.binary scopeTest m e) .one
def succeeds {n : Nat} (check : Program 3) (target f : Program 2) (m e : Term n) :=
  Formula.eq (.ternary check .zero (.binary target m e) (.binary f m e)) .one

def law (check : Program 3) (target f : Program 2) :=
  Formula.close 2 (.imp (admissible (.var 0) (.var 1))
    (succeeds check target f (.var 0) (.var 1)))

def generate (body : Program 2) := Target.closeFor (Target.wrapP 2 body)
def matrix (premise truth : Program 2) := Target.wrapP 3 (Target.pair premise
  (truth.apply₂ (.proj 1) (.zero 2)))

variable {n : Nat} {Δ : List (Formula n)}
def slots (m e : Term n) : Fin 2 → Term n := Fin.cases m (Fin.cases e Fin.elim0)

def closeEq (f : Program 2) (m e : Term n) :
    Proof Δ (.eq (.binary (Target.closeFor f) m e)
      (wrapped (.unary .succ m) (.binary f m e))) :=
  binaryComp closeProgram _ _ (slots m e)
    (unaryComp .succ _ _ (.equation (.proj 0 (slots m e)))) (.refl _)

def introEq (f : Program 2) (m e : Term n) :
    Proof Δ (.eq (.binary (generate f) m e)
      (wrapped (.unary .succ m) (Scan.introCode (.binary f m e)))) :=
  (closeEq _ m e).eqTrans (mapTwo closeProgram (.refl _)
    (binaryComp .nodeCode _ _ (slots m e) (constantAt 2 _) (.refl _)))

def statementEq (p a : Program 2) (m e : Term n) :
    Proof Δ (.eq (.binary (Target.closeFor (matrix p a)) m e)
      (wrapped (.unary .succ m) (Scan.arrow (.binary p m e) (.binary a e .zero)))) :=
  (closeEq _ m e).eqTrans (mapTwo closeProgram (.refl _)
    (binaryComp .nodeCode _ _ (slots m e) (constantAt 3 _) (binaryComp .nodeCode _ _ _
      (.refl _) (binaryComp a _ _ _ (.equation (.proj 1 (slots m e))) (.equation (.zero _))))))

def child (other p a f : Program 2) (m e : Term n) :=
  Formula.eq (Scan.read (Scan.withIntro other) (.binary f m e))
    (Scan.seq (.unary .succ m) (Scan.cons (.binary p m e) .zero) (.binary a e .zero))

def finish (other p a f : Program 2) (m e : Term n)
    (h : Proof Δ (child other p a f m e)) :
    Proof Δ (succeeds (Scan.check (Scan.withIntro other))
      (Target.closeFor (matrix p a)) (generate f) m e) :=
  (mapThree _ (.refl _) (statementEq p a m e) (introEq f m e)).eqTrans
    (Scan.closeImplication other h)

def closeCertificate (other p a f : Program 2)
    (h : Proof [admissible (.var 0) (.var 1)] (child other p a f
      (.var (n := 2) 0) (.var 1))) :
    Proof [] (law (Scan.check (Scan.withIntro other)) (Target.closeFor (matrix p a))
      (generate f)) :=
  Proof.close (.impIntro (finish other p a f _ _ h))

end TimeTravelZF.Arithmetic.Certificate.Uniform