import TimeTravelZF.CertificateSourceFormula

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SourceProgram
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

def checked (u : Program 1) :=
  ifOne (Symbol.valid.apply₂ u (constNat 1 2)) u (constNat 1 (program (.zero 2)))
def raw := formP.apply₂ (.proj 0 : Program 1) (.zero 1)
def generator := checked raw

theorem checkedEq (u : Program 1) (x : Nat) (p : Program 2)
    (h : u.eval (Fin.cases x Fin.elim0) = program p) :
    (checked u).eval (Fin.cases x Fin.elim0) = program p := by
  rw [checked,eval_ifOne,app₂,eval_constNat,h,(Symbol.validIff _ _).mpr ⟨p,rfl⟩,ite_eq_left rfl]

theorem rootEval (p : Program 2) (x : Nat) :
    (p.apply₂ (.proj 0 : Program 1) (.zero 1)).eval (Fin.cases x Fin.elim0) =
      p.eval (two x 0) := rfl

theorem slotEval (p : Program 1) (x : Nat) :
    Pattern.eval (Fin.cases x Fin.elim0) (.unary p (.var (n := 1) 0)) =
      p.eval (Fin.cases x Fin.elim0) := rfl

theorem generatorEq (A : Signed.Formula) :
    generator.eval (Fin.cases A.code Fin.elim0) = program (symbol A) :=
  checkedEq raw A.code _ ((rootEval formP A.code).trans (formEq A))

def checkedOk (u : Program 1) (x : Term n) :
    Proof Δ (symbolOk (.numeral 2) (.unary (checked u) x)) := by
  let xs : Fin 1 → Term n := Fin.cases x Fin.elim0
  let t := Symbol.valid.apply₂ u (constNat 1 2)
  let E := Formula.eq (.app t xs) .one
  refine TreeScan.Orient.split E ?_ ?_
  · have h : Proof (E :: Δ) E := .logical (.premise .zero)
    have v := TreeScan.Orient.selectYes (v := constNat 1 (program (.zero 2))) h (.refl (.app u xs))
    have e := binaryComp Symbol.valid u _ xs (Δ := E :: Δ) (.refl _) (constantAt 2 xs)
    exact (mapTwo Symbol.valid v (.refl _)).eqTrans (e.symmEq.eqTrans h)
  · have h : Proof (E.neg :: Δ) E.neg := .logical (.premise .zero)
    have v := TreeScan.Orient.selectNo (u := u) h (constantAt (program (.zero 2)) xs)
    exact (mapTwo Symbol.valid v (.refl _)).eqTrans (fixedSymbol (.zero 2))

def value (x : Term n) := appCode (.numeral 2) (.unary generator x)
  (cons (.numeral Base.Equations.literal) (cons (.numeral Base.Equations.literal) .zero))

def valueOk (x w : Term n) : Proof Δ (expression w (value x)) :=
  applicationOk (checkedOk raw x) (consArgs (literalOk w) (consArgs (literalOk w) (nilArgs w)))

theorem valueEq (A : Signed.Formula) (r : Nat) :
    Pattern.eval (Fin.cases A.code Fin.elim0) (value (.var (n := 1) 0)) =
      term (NumericBridge.quoted (n := r) Signed.Term.var A) := by
  have e : Pattern.eval (Fin.cases A.code Fin.elim0) (.unary generator (.var (n := 1) 0)) =
      program (symbol A) := (slotEval generator A.code).trans (generatorEq A)
  simp only [value,appCode,Pattern.consEval,Pattern.numeralEval,e]
  rfl

end TimeTravelZF.Arithmetic.Certificate.SourceProgram