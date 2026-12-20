import TimeTravelZF.CertificatePacking

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Assembly
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}


def packedAt (j : Nat) (valid : ∀ {m : Nat} {Γ : List (Formula m)},
    Proof Γ (symbolOk (.numeral 2) (.numeral j))) (w i : Term n) :
    Proof Δ (packedClaim j w i) := by
  let A := packedClaim j (rise w) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,packedClaim,lower,expression,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_one,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (moveExpr (iterBase _ _) (literalOk w))
    · simp only [A,packedClaim,lower,expression,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_one,Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact packedNext j valid _ _
  simpa only [A,packedClaim,lower,expression,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_one,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def packedOk (i : Term n) :
    Proof Δ (expression (.unary .succ i) (.unary Target.tuple i)) :=
  (packedAt (program .nodeCode) (fun {_ _} => fixedSymbol .nodeCode) (.unary .succ i) i).impElim
    (withinOf (addZero _))

def premiseAt (j l : Nat) (num pack : Program 1)
    (u : Proof Δ (symbolOk (.numeral 2) (.numeral j)))
    (v : Proof Δ (symbolOk (.numeral 2) (.numeral l)))
    (h : Proof Δ (expression w (.unary num b))) (r : Proof Δ (expression w (.unary pack a)))
    (lt : Proof Δ (lower w .one)) :
    Proof Δ (well w (.binary (Target.premiseFor j l num pack) a b)) := by
  let xs := slots a b
  have p : Proof Δ (.eq (.app (.proj 0) xs) a) := .equation (.proj 0 xs)
  have q : Proof Δ (.eq (.app (.proj 1) xs) b) := .equation (.proj 1 xs)
  have e := binaryAt l (unaryComp num _ xs q) (unaryComp pack _ xs p)
  have z := (constantAt (Coding.node 0 0) xs (Δ := Δ)).eqTrans (nodeNumeral 0 0)
  have t := wrapAt 1 (pairAt (binaryAt j z e) (constantAt TI.unitCode xs))
  have inner := applicationOk v (consArgs h (consArgs r (nilArgs w)))
  have outer := applicationOk u (consArgs (variableOk lt) (consArgs inner (nilArgs w)))
  exact (mapTwo Sentence.valid t (.refl _)).eqTrans (equalsOk outer (unitOk w))

end TimeTravelZF.Arithmetic.Certificate.Assembly

namespace TimeTravelZF.Arithmetic.Certificate.Uniform
open Program PRLogic PRA Scan Assembly Inaccessible
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal

def checkedContext (k : Nat) : Proof hypotheses (envOk width (context k)) := by
  have le : Proof hypotheses (lower width .one) :=
    withinOf ((succAdd .zero (.var 0)).eqTrans (mapOne .succ (zeroAdd _)))
  exact extendEnv (premiseAt (program (Theory.check k)) (program .conclusionAt)
    Target.numerals Target.tuple (fixedSymbol (Theory.check k)) (fixedSymbol .conclusionAt)
    (numeralOk width (.var 1)) (packedOk (.var 0)) le) (nilEnv width)

def reduce (k : Nat) (p : Term 2) (ok : Proof hypotheses (well width conclusion))
    (bad : refutation k p) : requirement k (body k p) :=
  fromRefutation k p (checkedContext k) ok bad

end TimeTravelZF.Arithmetic.Certificate.Uniform