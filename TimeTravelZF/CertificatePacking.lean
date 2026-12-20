import TimeTravelZF.CertificateLiteral

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Assembly
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}


variable {i : Nat} {ρ : Fin i → Term n} {p q : Program i}

def pairAt (u : Proof Δ (.eq (.app p ρ) x)) (v : Proof Δ (.eq (.app q ρ) y)) :
    Proof Δ (.eq (.app (nodeCode.apply₂ p q) ρ) (cons x y)) :=
  binaryComp .nodeCode p q ρ u v

def wrapAt (j : Nat) (u : Proof Δ (.eq (.app f (slots a b)) x)) :
    Proof Δ (.eq (.app (Target.wrapP j f) (slots a b)) (cons (.numeral j) x)) :=
  pairAt (constantAt j _) u

def binaryAt (j : Nat) (u : Proof Δ (.eq (.app f (slots a b)) x))
    (v : Proof Δ (.eq (.app k (slots a b)) y)) :
    Proof Δ (.eq (.app (Target.binary j f k) (slots a b))
      (appCode (.numeral 2) (.numeral j) (cons x (cons y .zero)))) :=
  wrapAt 1 (wrapAt 2 (wrapAt j (pairAt u (pairAt v (constantAt 0 _)))))

def numeralNext (i : Term n) (h : Proof Δ (expression w (.unary Target.numerals i))) :
    Proof Δ (expression w (.unary Target.numerals (.unary .succ i))) := by
  let xs := slots i (.unary Target.numerals i)
  have p : Proof Δ (.eq (.app (.proj 1) xs) (.unary Target.numerals i)) := .equation (.proj 1 xs)
  have e := wrapAt 1 (wrapAt 1 (wrapAt (program .succ) (pairAt p (constantAt 0 xs))))
  exact moveExpr ((iterStep _ _ i).eqTrans e) (appOne .succ h)

def numeralOk (w i : Term n) : Proof Δ (expression w (.unary Target.numerals i)) := by
  let A := expression (rise w) (.unary Target.numerals (.var 0))
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,expression,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_one,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact moveExpr (iterBase _ _) (literalOk w)
    · simp only [A,expression,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_one,Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (numeralNext _ (.logical (.premise .zero)))
  simpa only [A,expression,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_one,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def packedClaim (f : Nat) (w i : Term n) :=
  Formula.imp (lower w (.unary .succ i)) (expression w (.unary (Target.tupleFor f) i))

def packedNext (j : Nat) (valid : Proof Δ (symbolOk (.numeral 2) (.numeral j))) (w i : Term n) :
    Proof Δ (.imp (packedClaim j w i) (packedClaim j w (.unary .succ i))) := by
  refine .impIntro (.impIntro ?_)
  let Γ := lower w (.unary .succ (.unary .succ i)) :: packedClaim j w i :: Δ
  have le : Proof Γ (lower w (.unary .succ (.unary .succ i))) := .logical (.premise .zero)
  have ih : Proof Γ (packedClaim j w i) := .logical (.premise (.succ .zero))
  have old := ih.impElim (withinPrev le)
  let xs := slots i (.unary (Target.tupleFor j) i)
  have p : Proof Γ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have r : Proof Γ (.eq (.app (.proj 1) xs) (.unary (Target.tupleFor j) i)) := .equation (.proj 1 xs)
  have e := binaryAt j (wrapAt 0 (unaryComp .succ _ xs p)) r
  exact moveExpr ((iterStep _ _ i).eqTrans e) (applicationOk (PRA.under _ (PRA.under _ valid))
    (consArgs (variableOk le) (consArgs old (nilArgs w))))

end TimeTravelZF.Arithmetic.Certificate.Assembly