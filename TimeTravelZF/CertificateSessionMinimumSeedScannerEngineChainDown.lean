import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineArityRename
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

def depth (o : Bool) (d : Term n) := if o then Term.unary .succ d else d
def down (o : Bool) := if o then ObjectCode.down else ChainCode.down
def payload (o : Bool) (x : Term n) := if o then ObjectCode.rhs x else ChainCode.rhs x
def source (o : Bool) (x : Term n) := if o then ObjectCode.lhs x else ChainCode.lhs x
def arg (o : Bool) (x : Term n) := if o then ObjectCode.slot x else ChainCode.variableCode x
def patternAt (o : Bool) := if o then ObjectCode.leaf (n := 4) else ChainCode.left (n := 4)
def leaf (o : Bool) (x : Term n) :=
  operation (patternAt o) (source o x) (payload o x) (arg o x) (ctx x)
def page (o : Bool) (x : Term n) := cons (payload o x) (cons (ctx x) (leaf o x))
def descend (o : Bool) (x : Term n) :=
  let b := payload o x
  let g := ctx x
  cons (ChainCode.dec x) (cons (first (rest x)) (cons (operation deny b g b g)
    (cons (page o x) (stack x))))

theorem downSub (σ : Fin n → Term m) :
    (descend o x).subst σ = descend o (x.subst σ) := by
  cases o <;> simp only [descend,payload,source,arg,page,leaf,cons,operation,Pattern.substExpr,fourSub,
    ChainCode.lhs,ChainCode.rhs,ChainCode.schema,ChainCode.variableCode,ChainCode.dec,ChainCode.translate,
    ObjectCode.lhs,ObjectCode.rhs,ObjectCode.objs,ObjectCode.under,ObjectCode.opened,ObjectCode.slot,
    ObjectCode.dec,ctx,stack,first,rest,Term.subst_binary,Term.subst_unary,Term.subst_ternary,
    Term.subst_zero,Term.subst_one,Bool.false_eq_true,↓reduceIte]

theorem backSub (σ : Fin n → Term m) :
    (ascend x).subst σ = ascend (x.subst σ) := by
  simp only [ascend,cons,operation,Pattern.substExpr,fourSub,first,rest,Term.subst_binary,Term.subst_unary]

def downEq (o : Bool) (x : Term n) : Proof Δ (.eq (.unary (down o) x) (descend o x)) := by
  have e := termEq (Δ := Δ) (Fin.cases x Fin.elim0) (descend o (.var 0))
  rw [downSub] at e
  cases o <;> exact e

def backEq (x : Term n) : Proof Δ (.eq (.unary ChainCode.back x) (ascend x)) := by
  have e := termEq (Δ := Δ) (Fin.cases x Fin.elim0) (ascend (.var 0))
  rw [backSub] at e
  exact e

def state (o : Bool) (d b c i : Term n) := Term.binary (run (down o)) i (push (depth o d) b c)

def desc (o : Bool) (d b c i : Term n) :
    Proof Δ (.eq (state o d b c (.unary .succ i)) (descend o (state o d b c i))) :=
  (next (down o) i _).eqTrans (downEq _ _)

def stackNext (o : Bool) (d b c i : Term n) :
    Proof Δ (.eq (stack (state o d b c (.unary .succ i)))
      (cons (page o (state o d b c i)) (stack (state o d b c i)))) :=
  restEq (restEq (restEq (desc _ _ _ _ _)))

def prepared (d b c : Term n) := Formula.conj (valid d b) (expression (.unary .succ d) c)
def before (o : Bool) (d b c i : Term n) :=
  let x := state o d b c i
  Formula.conj (.eq (first x) (.binary .sub (depth o d) i)) (.conj (.eq (first (rest x)) b)
    (expression (.unary .succ d) (ctx x)))

def remaining (h : Proof Δ (before o d b c i)) (lt : Proof Δ (lower (depth o d) (.unary .succ i))) :
    Proof Δ (.eq (first (state o d b c i)) (.unary .succ (ChainCode.dec (state o d b c i)))) := by
  have a := h.conjLeft.eqTrans (posDiff lt)
  exact a.eqTrans (mapOne .succ ((mapOne .pred a).eqTrans (predSucc _)).symmEq)

def cap (h : Proof Δ (before o d b c i)) (lt : Proof Δ (lower (depth o d) (.unary .succ i))) :
    Proof Δ (lower (depth o d) (first (state o d b c i))) :=
  TreeScan.replaceBound (.refl _) h.conjLeft.symmEq (withinOf ((addComm _ _).eqTrans (withinPrev lt)))

def objValid (ok : Proof Δ (valid d (first (rest x)))) : Proof Δ (valid d (ObjectCode.objs x)) :=
  Bounds.transport (Arity.objects _ _).symmEq ok

def advanceBody (ready : Proof Δ (prepared d b c)) (h : Proof Δ (before o d b c i))
    (lt : Proof Δ (lower (depth o d) (.unary .succ i))) :
    Proof Δ (expression (.unary .succ d) (payload o (state o d b c i))) := by
  have ok := Arity.move h.conjRight.conjLeft ready.conjLeft
  cases o
  · have bound := TreeScan.replaceBound (.refl _) (remaining h lt) (cap h lt)
    exact Arity.Instance.atRemaining (withinPrev bound) ok
  · exact Arity.Instance.zero (Arity.Rename.preserve _ _ (objValid ok))

def advanceSource (ready : Proof Δ (prepared d b c)) (h : Proof Δ (before o d b c i))
    (lt : Proof Δ (lower (depth o d) (.unary .succ i))) :
    Proof Δ (expression (.unary .succ d) (source o (state o d b c i))) := by
  have ok := Arity.move h.conjRight.conjLeft ready.conjLeft
  cases o
  · have bound := TreeScan.replaceBound (.refl _) (remaining h lt) (cap h lt)
    exact moveExpr (mapTwo Substitution.raise (remaining h lt) (.refl _))
      (Arity.Instance.underRemaining bound ok)
  · exact Arity.Instance.zero (Arity.Rename.preserve _ _ (objValid ok))

def advanceArg (h : Proof Δ (before o d b c i)) (lt : Proof Δ (lower (depth o d) (.unary .succ i))) :
    Proof Δ (expression (.unary .succ d) (arg o (state o d b c i))) := by
  cases o
  · exact variableOk (TreeScan.incBound (cap h lt))
  · exact numeralOk _ _

def advanceLeaf (ready : Proof Δ (prepared d b c)) (h : Proof Δ (before o d b c i))
    (lt : Proof Δ (lower (depth o d) (.unary .succ i))) :
    Proof Δ (expression (.unary .succ d) (leaf o (state o d b c i))) :=
  Sequence.assemble _ (advanceSource ready h lt) (advanceBody ready h lt)
    (advanceArg h lt) h.conjRight.conjRight

def advancePage (ready : Proof Δ (prepared d b c)) (h : Proof Δ (before o d b c i))
    (lt : Proof Δ (lower (depth o d) (.unary .succ i))) : Proof Δ (before o d b c (.unary .succ i)) := by
  have e := desc (Δ := Δ) o d b c i
  have v := Groups.denyOk (advanceBody ready h lt) h.conjRight.conjRight
  exact .conjIntro ((headEq e).eqTrans ((mapOne .pred h.conjLeft).eqTrans (subSucc (depth o d) i).symmEq))
    (.conjIntro ((headEq (restEq e)).eqTrans h.conjRight.conjLeft)
      (moveExpr (headEq (restEq (restEq e))) v))

def law (o : Bool) (d b c i : Term n) :=
  Formula.imp (prepared d b c) (.imp (lower (depth o d) i) (before o d b c i))

def firstLaw (d b c : Term n) : Proof Δ (law o d b c .zero) := by
  let H := lower (depth o d) .zero
  let K := prepared d b c
  have e := base (Δ := H :: K :: Δ) (down o) (push (depth o d) b c)
  have ok : Proof (H :: K :: Δ) K := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (.conjIntro ((headEq e).eqTrans (subZero (depth o d)).symmEq)
    (.conjIntro (headEq (restEq e)) (moveExpr (headEq (restEq (restEq e))) ok.conjRight))))

def nextLaw (h : Proof Δ (law o d b c i)) : Proof Δ (law o d b c (.unary .succ i)) := by
  let H := lower (depth o d) (.unary .succ i)
  let K := prepared d b c
  have ok : Proof (H :: K :: Δ) K := .logical (.premise (.succ .zero))
  have lt : Proof (H :: K :: Δ) H := assumeEq
  exact .impIntro (.impIntro (advancePage ok (((PRA.under H (PRA.under K h)).impElim ok).impElim
    (withinPrev lt)) lt))

theorem lawSub (σ : Fin n → Term m) :
    (law o d b c i).subst σ = law o (d.subst σ) (b.subst σ) (c.subst σ) (i.subst σ) := by
  cases o <;> simp only [depth,Bool.false_eq_true,↓reduceIte,law,prepared,Arity.valid,Bounds.valid,Bounds.fitsWidth,Script.Scan.scopeValue,Formula.neg,nonzeroTerm,lower,before,ctx,state,push,cons,first,rest,expression,Formula.subst,
    Term.subst_unary,Term.subst_binary,Term.subst_ternary,Term.subst_one,Term.subst_zero]

def pass (o : Bool) (d b c i : Term n) : Proof Δ (law o d b c i) := by
  let A := law o (rise d) (rise b) (rise c) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.imp (.eq _ _) .falsum) (.eq _ _)) (.imp (.eq _ _)
      (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))) ?_ ?_
    · simp only [A,Formula.instantiate,lawSub,dropRise,Term.subst,Fin.cases_zero]
      exact firstLaw _ _ _
    · simp only [A,atSuccessor,lawSub,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (nextLaw (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,lawSub,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h
end Chains
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner




