import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainDown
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

namespace Chains
open Scan.MP (lhs rhs)
open SeedDenotation (tagEq pairEq tagOk pairOk)
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel.Inputs.Test (termEq)
open Indexed (X W fetch scan)
open Translation (split leftAt rightAt fromLeft fromRight fromTail lhsLt rhsLt)
open Script.Scan (liveEq nonzeroTerm)
variable {w a b x y i j d : Term n} {f g : Program 2}

open TupleCode (first rest ctx stack run)
open GroupCode (operation deny)
open ChainCode (ascend)
open Arity (valid)
variable {o : Bool}
open RootCut (four)

open Sequence (base next headEq restEq push fourSub)
variable {u v z p t h c : Term n}

def backAt (o : Bool) (d b c t i : Term n) :=
  Term.binary (run ChainCode.back) i (cons t (stack (state o d b c (depth o d))))

def returning (o : Bool) (d b c t i : Term n) :=
  let y := backAt o d b c t i
  Formula.conj (.eq (rest y) (stack (state o d b c (.binary .sub (depth o d) i))))
    (expression (.unary .succ d) (first y))

def updated (ready : Proof Δ (prepared d b c)) (v : Proof Δ (expression (.unary .succ d) (first y)))
    (lt : Proof Δ (lower (depth o d) (.unary .succ i)))
    (e : Proof Δ (.eq (rest y) (cons (page o (state o d b c i)) (stack (state o d b c i))))) :
    Proof Δ (expression (.unary .succ d) (first (ascend y))) := by
  have h := ((pass o _ _ _ _).impElim ready).impElim (withinPrev lt)
  have a := headEq e
  have l := moveExpr (headEq a) (advanceBody ready h lt)
  have r := moveExpr (headEq (restEq a)) h.conjRight.conjRight
  have q := moveExpr (restEq (restEq a)) (advanceLeaf ready h lt)
  exact moveExpr (headEq (.refl (ascend y))) (Sequence.assemble _ l r q v)

def ascendAt (ready : Proof Δ (prepared d b c)) (h : Proof Δ (returning o d b c t i))
    (lt : Proof Δ (lower (depth o d) (.unary .succ i))) : Proof Δ (returning o d b c t (.unary .succ i)) := by
  let j := Term.binary .sub (depth o d) (.unary .succ i)
  have low := TreeScan.replaceBound (.refl _) (posDiff lt)
    (withinOf ((addComm _ _).eqTrans (withinPrev lt)))
  have a := h.conjLeft.eqTrans ((mapOne headP (mapOne headP (mapOne headP
    (mapTwo (run (down o)) (posDiff lt) (.refl _))))).eqTrans (stackNext o d b c j))
  have step := (next (Δ := Δ) ChainCode.back i (cons t (stack (state o d b c (depth o d))))).eqTrans (backEq _)
  have k := updated ready h.conjRight low a
  exact .conjIntro ((restEq step).eqTrans (restEq a)) (moveExpr (mapOne tailP step) k)

def revLaw (o : Bool) (d b c t i : Term n) := Formula.imp (prepared d b c)
  (.imp (expression (.unary .succ d) t) (.imp (lower (depth o d) i) (returning o d b c t i)))

def revBase (d b c t : Term n) : Proof Δ (revLaw o d b c t .zero) := by
  let Γ := lower (depth o d) .zero :: expression (.unary .succ d) t :: prepared d b c :: Δ
  have e := base (Δ := Γ) ChainCode.back (cons t (stack (state o d b c (depth o d))))
  have l := mapOne headP (mapOne headP (mapOne headP
    (mapTwo (run (down o)) (subZero (Δ := Γ) (depth o d)).symmEq (.refl (push (depth o d) b c)))))
  exact .impIntro (.impIntro (.impIntro (.conjIntro ((restEq e).eqTrans l)
    (moveExpr (headEq e) (.logical (.premise (.succ .zero)))))))

def revStep (h : Proof Δ (revLaw o d b c t i)) : Proof Δ (revLaw o d b c t (.unary .succ i)) := by
  let H := lower (depth o d) (.unary .succ i)
  let K := expression (.unary .succ d) t
  let V := prepared d b c
  let Γ := H :: K :: V :: Δ
  have ok : Proof Γ V := .logical (.premise (.succ (.succ .zero)))
  have r : Proof Γ K := .logical (.premise (.succ .zero))
  have lt : Proof Γ H := assumeEq
  have a := (((PRA.under H (PRA.under K (PRA.under V h))).impElim ok).impElim r).impElim (withinPrev lt)
  exact .impIntro (.impIntro (.impIntro (ascendAt ok a lt)))

theorem revSub (σ : Fin n → Term m) :
    (revLaw o d b c t i).subst σ = revLaw o (d.subst σ) (b.subst σ) (c.subst σ) (t.subst σ) (i.subst σ) := by
  cases o <;> simp only [depth,Bool.false_eq_true,↓reduceIte,revLaw,prepared,Arity.valid,Bounds.valid,Bounds.fitsWidth,Script.Scan.scopeValue,Formula.neg,nonzeroTerm,lower,returning,backAt,stack,state,push,cons,first,rest,expression,Formula.subst,
    Term.subst_unary,Term.subst_binary,Term.subst_ternary,Term.subst_one,Term.subst_zero]

def reversePass (o : Bool) (d b c t i : Term n) : Proof Δ (revLaw o d b c t i) := by
  let A := revLaw o (rise d) (rise b) (rise c) (rise t) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.imp (.eq _ _) .falsum) (.eq _ _)) (.imp (.eq _ _)
      (.imp (.eq _ _) (.conj (.eq _ _) (.eq _ _))))) ?_ ?_
    · simp only [A,Formula.instantiate,revSub,dropRise,Term.subst,Fin.cases_zero]
      exact revBase _ _ _ _
    · simp only [A,atSuccessor,revSub,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (revStep (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,revSub,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h


def startOK (k : Nat) :
    Proof hypotheses (prepared (.var 0) (.binary AuxCode.base (.var 0) (.var 1)) (BookCode.start k)) :=
  .conjIntro (Arity.base (.logical (.premise .zero))) (Groups.bookStartOk k)

def objectOK (k : Nat) :
    Proof hypotheses (prepared (.var 0) ObjectCode.body (ObjectCode.start k)) :=
  .conjIntro (Arity.body (.logical (.premise .zero)))
    ((((pass false _ _ _ _).impElim (startOK k)).impElim (withinSelf _)).conjRight.conjRight)

def finishOK (k : Nat) :
    Proof hypotheses (expression width (ObjectCode.finish k)) := by
  have w := objectOK k
  have e := (((pass true _ _ _ _).impElim w).impElim (withinSelf _)).conjRight.conjRight
  have t := Arity.Instance.zero w.conjLeft
  exact Sequence.assemble _ t e t e

def proofOK (k : Nat) :
    Proof hypotheses (expression width (ObjectCode.proof k)) :=
  ((((reversePass true _ _ _ _ _).impElim (objectOK k)).impElim (finishOK k)).impElim (withinSelf _)).conjRight

def chainOK (k : Nat) :
    Proof hypotheses (expression width (ObjectCode.chain k)) :=
  ((((reversePass false _ _ _ _ _).impElim (startOK k)).impElim (proofOK k)).impElim (withinSelf _)).conjRight

end Chains
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
