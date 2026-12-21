import TimeTravelZF.CertificateRouteArchive

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}

namespace Plan
variable (P : Plan)



variable {i : Term n}

def preparePair (trial : Bool) (a b : Term n) :
    Proof Δ (.eq (prepare trial (Assembly.conj a b))
      (Assembly.conj (prepare trial a) (prepare trial b))) := by
  cases trial with
  | false => exact .refl _
  | true => exact Action.connective .shift 1 (by decide) (by decide) .one a b

def pairEq (trial : Bool) (t a b : Term n) :
    Proof Δ (.eq (atAddress trial t (Assembly.conj a b))
      (Assembly.conj (atAddress trial t a) (atAddress trial t b))) := by
  have h := mapTwo Substitution.instantiate (preparePair (Δ := Δ) trial a b) (.refl t)
  exact h.eqTrans ((Action.instanceEq _ t).eqTrans
    ((Action.connective (.inst t) 1 (by decide) (by decide) .zero _ _).eqTrans
      (pairMove 2 (Action.instanceEq _ _).symmEq (Action.instanceEq _ _).symmEq)))

def keyAt (i e : Term n) := atAddress P.trial (P.T e)
  (equals (.numeral keyCode) (.unary Target.numerals i))

def keyWell (arg : Proof Δ (expression (P.W e) (P.T e))) (i : Term n) :
    Proof Δ (well (P.W e) (P.keyAt i e)) :=
  atAddressOk P.trial arg (equalsOk (keyOk _) (numeralOk _ _))

def positiveEq (a i e : Term n) :
    Proof Δ (.eq (P.atIndex (cons .one a) i e) (Assembly.conj (P.keyAt i e) bottom)) :=
  (P.positive a i e).eqTrans ((pairEq _ _ _ _).eqTrans (pairMove 2 (.refl _) (bottomEq _ _)))

def negativeEq (a i e : Term n) :
    Proof Δ (.eq (P.atIndex (cons .zero a) i e)
      (Assembly.conj (P.keyAt i e) (atAddress P.trial (P.T e) (.unary P.claim a)))) :=
  (P.negative a i e).eqTrans (pairEq _ _ _ _)

def discard (w g k : Term n) :=
  let c := Assembly.conj k bottom
  let r := Assembly.row w (cons c g) bottom 4 (firstCode w g c)
  embedCode (Assembly.row w g (Assembly.neg c) 1 r) w g (Assembly.neg c)

def discardOk (L : HistoryInduction.Language) (ctx : Proof Δ (envOk w g))
    (k : Proof Δ (well w a)) :
    Proof Δ ((rules L).ok (discard w g a) w g (Assembly.neg (Assembly.conj a bottom))) := by
  have c := andOk k (bottomOk _)
  exact embed L (introArithmetic ctx c (bottomOk _)
    (rightRow (extendEnv c ctx) (bottomOk _) (Assembly.premise ctx c)))

def skipCode (i e : Term n) := discard (P.W e) (P.G e) (P.keyAt i e)
def skipProgram := TreeScan.Travel.Inputs.Test.term
  (P.skipCode (.var (n := 3) 1) (.var 2))

theorem subSkip {m : Nat} (σ : Fin n → Term m) (i e : Term n) :
    (P.skipCode i e).subst σ = P.skipCode (i.subst σ) (e.subst σ) := by
  simp only [skipCode,discard,Assembly.conj,firstCode,Assembly.row,embedCode,seq,Assembly.neg,
    arrow,bottom,cons,keyAt,subAddress,W,G,T,subWidth,equals,Term.subst_binary,
    Term.subst_unary,Term.subst_one,Term.subst_zero,numberSubst]

def skipEq (x i e : Term n) : Proof Δ (.eq (.ternary P.skipProgram x i e) (P.skipCode i e)) := by
  let σ : Fin 3 → Term n := Fin.cases x (Fin.cases i (Fin.cases e Fin.elim0))
  have h := TreeScan.Travel.Inputs.Test.termEq (Δ := Δ) σ (P.skipCode (.var 1) (.var 2))
  rw [subSkip] at h
  exact h

end Plan

end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode