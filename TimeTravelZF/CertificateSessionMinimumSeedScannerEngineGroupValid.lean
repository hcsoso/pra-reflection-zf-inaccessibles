import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineGroupDown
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

def backAt (d b c t i : Term n) :=
  Term.binary (run GroupCode.back) i (cons t (stack (state d b c d)))

def returning (d b c t i : Term n) :=
  let y := backAt d b c t i
  Formula.conj (.eq (rest y) (stack (state d b c (.binary .sub d i))))
    (expression (.unary .succ d) (first y))

def updated (ready : Proof Δ (Sequence.prepared d b c)) (v : Proof Δ (expression (.unary .succ d) (first y)))
    (lt : Proof Δ (lower d (.unary .succ i)))
    (e : Proof Δ (.eq (rest y) (cons (page (state d b c i)) (stack (state d b c i))))) :
    Proof Δ (expression (.unary .succ d) (first (ascend y))) := by
  have h := ((pass _ _ _ _).impElim ready).impElim (withinPrev lt)
  have a := headEq e
  have l := moveExpr (headEq a) (advanceInput h lt)
  have r := moveExpr (headEq (restEq a)) (advanceBody ready h lt)
  have q := moveExpr (restEq (restEq a)) h.conjRight.conjRight
  exact moveExpr (headEq (.refl (ascend y))) (combineOk l r q v)

def ascendAt (ready : Proof Δ (Sequence.prepared d b c)) (h : Proof Δ (returning d b c t i))
    (lt : Proof Δ (lower d (.unary .succ i))) : Proof Δ (returning d b c t (.unary .succ i)) := by
  let j := Term.binary .sub d (.unary .succ i)
  have low := TreeScan.replaceBound (.refl _) (posDiff lt)
    (withinOf ((addComm _ _).eqTrans (withinPrev lt)))
  have a := h.conjLeft.eqTrans ((mapOne headP (mapOne headP (mapOne headP
    (mapTwo (run down) (posDiff lt) (.refl _))))).eqTrans (stackNext d b c j))
  have step := (next (Δ := Δ) GroupCode.back i (cons t (stack (state d b c d)))).eqTrans (backEq _)
  have k := updated ready h.conjRight low a
  exact .conjIntro ((restEq step).eqTrans (restEq a)) (moveExpr (mapOne tailP step) k)

def revLaw (d b c t i : Term n) := Formula.imp (Sequence.prepared d b c)
  (.imp (expression (.unary .succ d) t) (.imp (lower d i) (returning d b c t i)))

def revBase (d b c t : Term n) : Proof Δ (revLaw d b c t .zero) := by
  let Γ := lower d .zero :: expression (.unary .succ d) t :: Sequence.prepared d b c :: Δ
  have e := base (Δ := Γ) GroupCode.back (cons t (stack (state d b c d)))
  have l := mapOne headP (mapOne headP (mapOne headP
    (mapTwo (run down) (subZero (Δ := Γ) d).symmEq (.refl (push d b c)))))
  exact .impIntro (.impIntro (.impIntro (.conjIntro ((restEq e).eqTrans l)
    (moveExpr (headEq e) (.logical (.premise (.succ .zero)))))))

def revStep (h : Proof Δ (revLaw d b c t i)) : Proof Δ (revLaw d b c t (.unary .succ i)) := by
  let H := lower d (.unary .succ i)
  let K := expression (.unary .succ d) t
  let V := Sequence.prepared d b c
  let Γ := H :: K :: V :: Δ
  have ok : Proof Γ V := .logical (.premise (.succ (.succ .zero)))
  have r : Proof Γ K := .logical (.premise (.succ .zero))
  have lt : Proof Γ H := assumeEq
  have a := (((PRA.under H (PRA.under K (PRA.under V h))).impElim ok).impElim r).impElim (withinPrev lt)
  exact .impIntro (.impIntro (.impIntro (ascendAt ok a lt)))

theorem revSub (σ : Fin n → Term m) :
    (revLaw d b c t i).subst σ = revLaw (d.subst σ) (b.subst σ) (c.subst σ) (t.subst σ) (i.subst σ) := by
  simp only [revLaw,Sequence.prepared,lower,returning,backAt,stack,state,push,cons,first,rest,expression,Formula.subst,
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

def preparedAt (k : Nat) :
    Proof hypotheses (Sequence.prepared (.var 0) GroupCode.core (GroupCode.start k)) :=
  .conjIntro coreOk (denyOk targetOk (Sequence.contextOk k))

def contextOk (k : Nat) : Proof hypotheses (expression width (ctx (GroupCode.saved k))) :=
  (((pass _ _ _ _).impElim (preparedAt k)).impElim (withinSelf _)).conjRight.conjRight

def endOk (k : Nat) : Proof hypotheses (expression width (GroupCode.endProof k)) :=
  Sequence.assemble _ (CodeValidity.leastOk width) (CodeValidity.matrixOk width) denialOk (contextOk k)

def treeOk (k : Nat) : Proof hypotheses (expression width (GroupCode.tree k)) :=
  ((((reversePass _ _ _ _ _).impElim (preparedAt k)).impElim (endOk k)).impElim (withinSelf _)).conjRight

def entryOk (k : Nat) : Proof hypotheses (expression width (BookCode.entry k)) :=
  Sequence.assemble _ targetOk (Sequence.contextOk k) targetOk (Sequence.contextOk k)

def bookStartOk (k : Nat) : Proof hypotheses (expression width (BookCode.start k)) :=
  denyOk (CodeValidity.book width) (entryOk k)

def insertOk (k : Nat) {s y : Term 2}
    (p : Proof hypotheses (symbolOk (.numeral 2) s)) (t : Proof hypotheses (expression width y)) :
    Proof hypotheses (expression width (BookCode.insert k s y)) :=
  Sequence.assemble _ (CodeValidity.book width) (entryOk k) (SourceProgram.Checked.runOk width p) t

def cutOk (k : Nat) {y : Term 2} (t : Proof hypotheses (expression width y)) :
    Proof hypotheses (expression width (GroupCode.cut k y)) :=
  Sequence.assemble _ targetOk (Sequence.contextOk k) t (treeOk k)

def branchOk (k : Nat) {s : Term 2} (p : Proof hypotheses (symbolOk (.numeral 2) s))
    (t : Proof hypotheses (expression width (ObjectCode.chain k))) :
    Proof hypotheses (expression width (Unary.branch k s)) :=
  cutOk k (insertOk k (CodeValidity.assemble p) t)

end Groups
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
