import TimeTravelZF.CertificateSessionMinimumSeedScannerTuple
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

namespace Sequence
open Scan.MP (lhs rhs)
open SeedDenotation (tagEq pairEq tagOk pairOk)
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel.Inputs.Test (termEq)
open Indexed (X W fetch scan)
open Translation (split leftAt rightAt fromLeft fromRight fromTail lhsLt rhsLt)
open Script.Scan (liveEq nonzeroTerm)
variable {w a b x y i j d : Term n} {f g : Program 2}

open TupleCode (first rest ctx stack run blocks build down ascend)
open RootCut (four)
variable {u v z p t h c : Term n}

def prepared (d b c : Term n) :=
  Formula.conj (expression (.unary .succ d) b) (expression (.unary .succ d) c)

def before (d b c i : Term n) :=
  let x := state d b c i
  Formula.conj (.eq (first x) (.binary .sub d i)) (.conj (.eq (first (rest x)) b)
    (expression (.unary .succ d) (ctx x)))

def advanceInput (h : Proof Δ (before d b c i)) (lt : Proof Δ (lower d (.unary .succ i))) :
    Proof Δ (expression (.unary .succ d) (TupleCode.input (state d b c i))) :=
  variableOk (TreeScan.incBound (TreeScan.replaceBound (.refl _) h.conjLeft.symmEq
    (withinOf ((addComm _ _).eqTrans (withinPrev lt)))))

def advanceBody (ready : Proof Δ (prepared d b c)) (h : Proof Δ (before d b c i))
    (lt : Proof Δ (lower d (.unary .succ i))) :
    Proof Δ (expression (.unary .succ d) (TupleCode.body (state d b c i))) := by
  have l := Lifting.varBound (advanceInput h lt)
  have p := h.conjLeft.eqTrans (posDiff lt)
  have e := (mapOne .succ ((mapOne .pred p).eqTrans (predSucc _))).eqTrans p.symmEq
  exact ((Matrix.prove _ _ _).impElim (moveExpr h.conjRight.conjLeft ready.conjLeft)).impElim
    (TreeScan.replaceBound (.refl _) e.symmEq (withinPrev l))

def advance (ready : Proof Δ (prepared d b c)) (h : Proof Δ (before d b c i))
    (lt : Proof Δ (lower d (.unary .succ i))) : Proof Δ (before d b c (.unary .succ i)) := by
  have e := desc (Δ := Δ) d b c i
  have v := buildOk (advanceInput h lt) (advanceBody ready h lt) h.conjRight.conjRight
  exact .conjIntro ((headEq e).eqTrans ((mapOne .pred h.conjLeft).eqTrans (subSucc d i).symmEq))
    (.conjIntro ((headEq (restEq e)).eqTrans h.conjRight.conjLeft)
      (moveExpr (headEq (restEq (restEq e))) v))

def law (d b c i : Term n) :=
  Formula.imp (prepared d b c) (.imp (lower d i) (before d b c i))

def firstLaw (d b c : Term n) : Proof Δ (law d b c .zero) := by
  let H := lower d .zero
  let K := prepared d b c
  have e := base (Δ := H :: K :: Δ) down (push d b c)
  have ok : Proof (H :: K :: Δ) K := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (.conjIntro ((headEq e).eqTrans (subZero d).symmEq)
    (.conjIntro (headEq (restEq e)) (moveExpr (headEq (restEq (restEq e))) ok.conjRight))))

def nextLaw (h : Proof Δ (law d b c i)) : Proof Δ (law d b c (.unary .succ i)) := by
  let H := lower d (.unary .succ i)
  let K := prepared d b c
  have ok : Proof (H :: K :: Δ) K := .logical (.premise (.succ .zero))
  have lt : Proof (H :: K :: Δ) H := assumeEq
  exact .impIntro (.impIntro (advance ok (((PRA.under H (PRA.under K h)).impElim ok).impElim
    (withinPrev lt)) lt))

theorem lawSub (σ : Fin n → Term m) :
    (law d b c i).subst σ = law (d.subst σ) (b.subst σ) (c.subst σ) (i.subst σ) := by
  simp only [law,prepared,lower,before,ctx,state,push,cons,first,rest,expression,Formula.subst,
    Term.subst_unary,Term.subst_binary,Term.subst_one,Term.subst_zero]

def pass (d b c i : Term n) : Proof Δ (law d b c i) := by
  let A := law (rise d) (rise b) (rise c) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.eq _ _) (.eq _ _)) (.imp (.eq _ _)
      (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))) ?_ ?_
    · simp only [A,Formula.instantiate,lawSub,dropRise,Term.subst,Fin.cases_zero]
      exact firstLaw _ _ _
    · simp only [A,atSuccessor,lawSub,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (nextLaw (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,lawSub,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h
end Sequence
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
