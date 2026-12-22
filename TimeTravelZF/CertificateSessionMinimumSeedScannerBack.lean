import TimeTravelZF.CertificateSessionMinimumSeedScannerDown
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

def backAt (d b c t i : Term n) :=
  Term.binary (run TupleCode.back) i (cons t (stack (state d b c d)))

def returning (d b c t i : Term n) :=
  let y := backAt d b c t i
  Formula.conj (.eq (rest y) (stack (state d b c (.binary .sub d i))))
    (expression (.unary .succ d) (first y))

def updated (ready : Proof Δ (prepared d b c)) (v : Proof Δ (expression (.unary .succ d) (first y)))
    (lt : Proof Δ (lower d (.unary .succ i)))
    (e : Proof Δ (.eq (rest y) (cons (page (state d b c i)) (stack (state d b c i))))) :
    Proof Δ (expression (.unary .succ d) (first (ascend y))) := by
  have h := ((pass _ _ _ _).impElim ready).impElim (withinPrev lt)
  have a := headEq e
  have l := moveExpr (headEq a) (advanceInput h lt)
  have r := moveExpr (headEq (restEq a)) (advanceBody ready h lt)
  have q := moveExpr (restEq (restEq a)) h.conjRight.conjRight
  exact moveExpr (headEq (.refl (ascend y))) (combineOk l r q v)

def ascendAt (ready : Proof Δ (prepared d b c)) (h : Proof Δ (returning d b c t i))
    (lt : Proof Δ (lower d (.unary .succ i))) : Proof Δ (returning d b c t (.unary .succ i)) := by
  let j := Term.binary .sub d (.unary .succ i)
  have low := TreeScan.replaceBound (.refl _) (posDiff lt)
    (withinOf ((addComm _ _).eqTrans (withinPrev lt)))
  have a := h.conjLeft.eqTrans ((mapOne headP (mapOne headP (mapOne headP
    (mapTwo (run down) (posDiff lt) (.refl _))))).eqTrans (stackNext d b c j))
  have step := (next (Δ := Δ) TupleCode.back i (cons t (stack (state d b c d)))).eqTrans (backEq _)
  have k := updated ready h.conjRight low a
  exact .conjIntro ((restEq step).eqTrans (restEq a)) (moveExpr (mapOne tailP step) k)

def revLaw (d b c t i : Term n) := Formula.imp (prepared d b c)
  (.imp (expression (.unary .succ d) t) (.imp (lower d i) (returning d b c t i)))

def revBase (d b c t : Term n) : Proof Δ (revLaw d b c t .zero) := by
  let Γ := lower d .zero :: expression (.unary .succ d) t :: prepared d b c :: Δ
  have e := base (Δ := Γ) TupleCode.back (cons t (stack (state d b c d)))
  have l := mapOne headP (mapOne headP (mapOne headP
    (mapTwo (run down) (subZero (Δ := Γ) d).symmEq (.refl (push d b c)))))
  exact .impIntro (.impIntro (.impIntro (.conjIntro ((restEq e).eqTrans l)
    (moveExpr (headEq e) (.logical (.premise (.succ .zero)))))))

def revStep (h : Proof Δ (revLaw d b c t i)) : Proof Δ (revLaw d b c t (.unary .succ i)) := by
  let H := lower d (.unary .succ i)
  let K := expression (.unary .succ d) t
  let V := prepared d b c
  let Γ := H :: K :: V :: Δ
  have ok : Proof Γ V := .logical (.premise (.succ (.succ .zero)))
  have r : Proof Γ K := .logical (.premise (.succ .zero))
  have lt : Proof Γ H := assumeEq
  have a := (((PRA.under H (PRA.under K (PRA.under V h))).impElim ok).impElim r).impElim (withinPrev lt)
  exact .impIntro (.impIntro (.impIntro (ascendAt ok a lt)))

theorem revSub (σ : Fin n → Term m) :
    (revLaw d b c t i).subst σ = revLaw (d.subst σ) (b.subst σ) (c.subst σ) (t.subst σ) (i.subst σ) := by
  simp only [revLaw,prepared,lower,returning,backAt,stack,state,push,cons,first,rest,expression,Formula.subst,
    Term.subst_unary,Term.subst_binary,Term.subst_one,Term.subst_zero]

def reversePass (d b c t i : Term n) : Proof Δ (revLaw d b c t i) := by
  let A := revLaw (rise d) (rise b) (rise c) (rise t) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.eq _ _) (.eq _ _)) (.imp (.eq _ _)
      (.imp (.eq _ _) (.conj (.eq _ _) (.eq _ _))))) ?_ ?_
    · simp only [A,Formula.instantiate,revSub,dropRise,Term.subst,Fin.cases_zero]
      exact revBase _ _ _ _
    · simp only [A,atSuccessor,revSub,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (revStep (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,revSub,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h
end Sequence
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
