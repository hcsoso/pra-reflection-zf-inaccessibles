import TimeTravelZF.CertificateSessionMinimumSeedScannerMatrix
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

namespace Matrix
open Scan.MP
open SeedDenotation (tagEq pairEq tagOk pairOk)
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel.Inputs.Test (termEq)
open Indexed (X W fetch scan)
open Translation (split leftAt rightAt fromLeft fromRight fromTail lhsLt rhsLt)
open Script.Scan (liveEq nonzeroTerm)
variable {w a b x y i j d : Term n} {f g : Program 2}

open TupleCode (blocks layer)
open RootCut (four)
open Transfer

def layerEq (j x : Term n) :
    Proof Δ (.eq (.binary layer j x)
      (Pattern.expr (slots j x) (TupleCode.frame (.var 0) (.var 1)))) := by
  have e := termEq (Δ := Δ) (slots j x)
    (Pattern.expr (Term.var (n := 2)) (TupleCode.frame (.var 0) (.var 1)))
  rw [Pattern.substExpr] at e
  exact e

def grow (w j x : Term n) := Formula.imp (expression w x)
  (.imp (lower w (.unary .succ j)) (expression w (.binary blocks j x)))

def first (w x : Term n) : Proof Δ (grow w .zero x) := by
  have e := (recBase (Δ := Δ) x (.proj 0) (TupleCode.stepFor layer)).eqTrans (.equation (.proj 0 _))
  exact .impIntro (.impIntro (moveExpr (PRA.under _ (PRA.under _ e)) (.logical (.premise (.succ .zero)))))

def stepEq (i x : Term n) :
    Proof Δ (.eq (.binary blocks (.unary .succ i) x)
      (.binary layer (cons .zero (.unary .succ i)) (.binary blocks i x))) := by
  let σ := Scan.inputs i (.binary blocks i x) x
  exact (recStep i x (.proj 0) (TupleCode.stepFor layer)).eqTrans (binaryComp layer _ _ σ
    (binaryComp .nodeCode _ _ σ (.equation (.zero σ)) (unaryComp .succ _ σ (.equation (.proj 0 σ))))
    (.equation (.proj 1 σ)))

def advance (h : Proof Δ (grow w i x)) : Proof Δ (grow w (.unary .succ i) x) := by
  let H := lower w (.unary .succ (.unary .succ i))
  let K := expression w x
  have a : Proof (H :: K :: Δ) H := assumeEq
  have p := ((PRA.under H (PRA.under K h)).impElim (.logical (.premise (.succ .zero)))).impElim (withinPrev a)
  refine .impIntro (.impIntro (moveExpr ((stepEq i x).eqTrans (layerEq _ _)) (Pattern.exprProof _ ?_ _)))
  exact Fin.cases (variableOk a) (Fin.cases p (fun j => Fin.elim0 j))

def prove (w i x : Term n) : Proof Δ (grow w i x) := by
  let A := grow (rise w) (.var 0) (rise x)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,grow,expression,lower,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_unary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero]
      exact first _ _
    · simp only [A,grow,expression,lower,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_unary,Term.subst_one,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (w := rise w) (x := rise x) (i := .var 0) (.logical (.premise .zero)))
  simpa only [A,grow,expression,lower,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def argsOk : Proof hypotheses (expression width TupleCode.args) := by
  let σ := slots (.var (n := 2) 0) (.var 1)
  have e := binaryComp blocks (.proj 0) MatrixCode.body σ (Δ := hypotheses) (.equation (.proj 0 σ)) (.refl _)
  exact moveExpr e (((prove _ _ _).impElim (bodyOk _ _)).impElim (withinSelf width))

def omegaOk (w : Term 2) : Proof hypotheses (expression w TupleCode.omega) := by
  unfold TupleCode.omega
  rw [MatrixCode.shapeEq 0]
  exact moveExpr (AnswerCode.exprEq _) (Pattern.exprProof _ (fun j => Fin.elim0 j) _)
end Matrix
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
