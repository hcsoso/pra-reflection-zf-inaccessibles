import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineGroupRows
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

open Sequence (base next headEq restEq push fourSub)
variable {u v z p t h c : Term n}

theorem downSub (σ : Fin n → Term m) :
    (GroupCode.descend x).subst σ = GroupCode.descend (x.subst σ) := by
  simp only [GroupCode.descend,cons,operation,Pattern.substExpr,fourSub,GroupCode.row,ctx,GroupCode.input,
    GroupCode.dec,stack,first,rest,Term.subst_binary,Term.subst_unary]

theorem backSub (σ : Fin n → Term m) :
    (ascend x).subst σ = ascend (x.subst σ) := by
  simp only [ascend,cons,operation,Pattern.substExpr,fourSub,first,rest,Term.subst_binary,Term.subst_unary]

def downEq (x : Term n) : Proof Δ (.eq (.unary down x) (GroupCode.descend x)) := by
  have e := termEq (Δ := Δ) (Fin.cases x Fin.elim0) (GroupCode.descend (.var 0))
  rw [downSub] at e
  exact e

def backEq (x : Term n) : Proof Δ (.eq (.unary GroupCode.back x) (ascend x)) := by
  have e := termEq (Δ := Δ) (Fin.cases x Fin.elim0) (ascend (.var 0))
  rw [backSub] at e
  exact e


def state (d b c i : Term n) := Term.binary (run down) i (push d b c)
def page (x : Term n) := cons (GroupCode.input x) (cons (GroupCode.row x) (ctx x))

def desc (d b c i : Term n) :
    Proof Δ (.eq (state d b c (.unary .succ i)) (GroupCode.descend (state d b c i))) :=
  (next down i _).eqTrans (downEq _)


def stackNext (d b c i : Term n) :
    Proof Δ (.eq (stack (state d b c (.unary .succ i)))
      (cons (page (state d b c i)) (stack (state d b c i)))) :=
  restEq (restEq (restEq (desc _ _ _ _)))

def combineOk (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b))
    (hc : Proof Δ (expression w c)) (hd : Proof Δ (expression w d)) :
    Proof Δ (expression w (operation Transfer.Assemble.withTail a b c d)) :=
  Pattern.exprProof (four a b c d)
    (Fin.cases ha (Fin.cases hb (Fin.cases hc (Fin.cases hd (fun i => Fin.elim0 i))))) _


def denyOk (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b)) :
    Proof Δ (expression w (operation deny a b a b)) :=
  Sequence.assemble _ ha hb ha hb

def before (d b c i : Term n) :=
  let x := state d b c i
  Formula.conj (.eq (first x) (.binary .sub d i)) (.conj (.eq (first (rest x)) b)
    (expression (.unary .succ d) (ctx x)))

def advanceInput (h : Proof Δ (before d b c i)) (lt : Proof Δ (lower d (.unary .succ i))) :
    Proof Δ (expression (.unary .succ d) (GroupCode.input (state d b c i))) :=
  argOk (TreeScan.incBound (TreeScan.replaceBound (.refl _)
    ((mapOne .succ ((mapOne .pred (h.conjLeft.eqTrans (posDiff lt))).eqTrans
      (predSucc _))).eqTrans (posDiff lt).symmEq).symmEq
    (withinOf ((addComm _ _).eqTrans (withinPrev lt)))))

def advanceBody (ready : Proof Δ (Sequence.prepared d b c)) (h : Proof Δ (before d b c i))
    (lt : Proof Δ (lower d (.unary .succ i))) :
    Proof Δ (expression (.unary .succ d) (GroupCode.row (state d b c i))) := by
  have e := (mapOne .pred (h.conjLeft.eqTrans (posDiff lt))).eqTrans (predSucc _)
  have l := TreeScan.replaceBound (.refl d) ((posDiff lt).eqTrans (mapOne .succ e.symmEq))
    (withinOf ((addComm _ _).eqTrans (withinPrev lt)))
  exact ((prove _ _ _).impElim (moveExpr h.conjRight.conjLeft ready.conjLeft)).impElim
    (TreeScan.incBound (withinPrev l))

def advancePage (ready : Proof Δ (Sequence.prepared d b c)) (h : Proof Δ (before d b c i))
    (lt : Proof Δ (lower d (.unary .succ i))) : Proof Δ (before d b c (.unary .succ i)) := by
  have e := desc (Δ := Δ) d b c i
  have v := denyOk (advanceBody ready h lt) h.conjRight.conjRight
  exact .conjIntro ((headEq e).eqTrans ((mapOne .pred h.conjLeft).eqTrans (subSucc d i).symmEq))
    (.conjIntro ((headEq (restEq e)).eqTrans h.conjRight.conjLeft)
      (moveExpr (headEq (restEq (restEq e))) v))

def law (d b c i : Term n) :=
  Formula.imp (Sequence.prepared d b c) (.imp (lower d i) (before d b c i))

def firstLaw (d b c : Term n) : Proof Δ (law d b c .zero) := by
  let H := lower d .zero
  let K := Sequence.prepared d b c
  have e := base (Δ := H :: K :: Δ) down (push d b c)
  have ok : Proof (H :: K :: Δ) K := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (.conjIntro ((headEq e).eqTrans (subZero d).symmEq)
    (.conjIntro (headEq (restEq e)) (moveExpr (headEq (restEq (restEq e))) ok.conjRight))))

def nextLaw (h : Proof Δ (law d b c i)) : Proof Δ (law d b c (.unary .succ i)) := by
  let H := lower d (.unary .succ i)
  let K := Sequence.prepared d b c
  have ok : Proof (H :: K :: Δ) K := .logical (.premise (.succ .zero))
  have lt : Proof (H :: K :: Δ) H := assumeEq
  exact .impIntro (.impIntro (advancePage ok (((PRA.under H (PRA.under K h)).impElim ok).impElim
    (withinPrev lt)) lt))

theorem lawSub (σ : Fin n → Term m) :
    (law d b c i).subst σ = law (d.subst σ) (b.subst σ) (c.subst σ) (i.subst σ) := by
  simp only [law,Sequence.prepared,lower,before,ctx,state,push,cons,first,rest,expression,Formula.subst,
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
end Groups
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner


