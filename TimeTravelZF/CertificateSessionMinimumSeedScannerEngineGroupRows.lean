import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineAssemble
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
set_option maxHeartbeats 130000

namespace Groups
open Scan.MP (lhs rhs)
open SeedDenotation (tagEq pairEq tagOk pairOk)
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel.Inputs.Test (termEq)
open Indexed (X W fetch scan)
open Translation (split leftAt rightAt fromLeft fromRight fromTail lhsLt rhsLt)
open Script.Scan (liveEq nonzeroTerm)
variable {w a b x y i j d : Term n} {f g : Program 2}

open TupleCode (first rest ctx stack run)
open GroupCode (rows joinP argP down ascend operation deny)
open RootCut (four)
open Transfer
open Sequence (base next headEq restEq push fourSub prepared)
variable {u v z p t h c : Term n}

def joinEq (a b : Term n) :
    Proof Δ (.eq (GroupCode.join a b) (SeedDenotation.tag 9 (SeedDenotation.pair a b))) :=
  tagEq 9 (pairEq (.equation (.proj 0 (slots a b))) (.equation (.proj 1 (slots a b))))

def joinOk (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b)) :
    Proof Δ (expression w (GroupCode.join a b)) :=
  moveExpr (joinEq _ _) (tagOk 9 (pairOk ha hb))

theorem argumentSub (σ : Fin n → Term m) :
    (GroupCode.argument x).subst σ = GroupCode.argument (x.subst σ) := by
  simp only [GroupCode.argument,GroupCode.param,GroupCode.sameSlot,GroupCode.value,appCode,cons,
    Pattern.substExpr,fourSub,Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.subst_one,
    Inaccessible.Deduction.Permanent.Merge.Reserve.History.numberSubst]

def argEq (i : Term n) : Proof Δ (.eq (.unary argP i) (GroupCode.argument i)) := by
  have h := termEq (Δ := Δ) (Fin.cases i Fin.elim0) (GroupCode.argument (.var 0))
  rw [argumentSub] at h
  exact h

def argOk (lt : Proof Δ (lower w (.unary .succ (.unary .succ i)))) :
    Proof Δ (expression w (.unary argP i)) := by
  have hi := variableOk lt
  have hs : Proof Δ (expression w (GroupCode.sameSlot i)) := SourceProgram.Checked.runOk w (CodeValidity.same _)
  exact moveExpr (argEq i) (Sequence.assemble _ hi hs hi hs)

def stepEq (i x : Term n) :
    Proof Δ (.eq (.binary rows (.unary .succ i) x) (GroupCode.join (.unary argP i) (.binary rows i x))) := by
  let σ := Scan.inputs i (.binary rows i x) x
  exact (recStep i x (.proj 0) (GroupCode.step argP joinP)).eqTrans (binaryComp joinP _ _ σ
    (unaryComp argP _ σ (.equation (.proj 0 σ))) (.equation (.proj 1 σ)))

def grow (w j x : Term n) := Formula.imp (expression w x)
  (.imp (lower w (.unary .succ j)) (expression w (.binary rows j x)))

def startLaw (w x : Term n) : Proof Δ (grow w .zero x) := by
  have e := (recBase (Δ := Δ) x (.proj 0) (GroupCode.step argP joinP)).eqTrans (.equation (.proj 0 _))
  exact .impIntro (.impIntro (moveExpr (PRA.under _ (PRA.under _ e)) (.logical (.premise (.succ .zero)))))

def advance (h : Proof Δ (grow w i x)) : Proof Δ (grow w (.unary .succ i) x) := by
  let H := lower w (.unary .succ (.unary .succ i))
  let K := expression w x
  have a : Proof (H :: K :: Δ) H := assumeEq
  have p := ((PRA.under H (PRA.under K h)).impElim (.logical (.premise (.succ .zero)))).impElim (withinPrev a)
  exact .impIntro (.impIntro (moveExpr (stepEq i x) (joinOk (argOk a) p)))

def prove (w i x : Term n) : Proof Δ (grow w i x) := by
  let A := grow (rise w) (.var 0) (rise x)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,grow,expression,lower,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_unary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero]
      exact startLaw _ _
    · simp only [A,grow,expression,lower,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_unary,Term.subst_one,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (w := rise w) (x := rise x) (i := .var 0) (.logical (.premise .zero)))
  simpa only [A,grow,expression,lower,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h


def coreOk : Proof hypotheses (expression width GroupCode.core) :=
  joinOk (CodeValidity.leastOk width) (joinOk (CodeValidity.matrixOk width) denialOk)

def targetOk : Proof hypotheses (expression width GroupCode.target) :=
  ((prove _ _ _).impElim coreOk).impElim (withinSelf width)

end Groups
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
