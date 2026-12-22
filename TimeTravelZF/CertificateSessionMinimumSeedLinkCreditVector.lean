import TimeTravelZF.CertificateDenialChallenge
import TimeTravelZF.CertificateMatchingChecked

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.Root
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open ClaimCode TreeScan
open Template (Row pairMove)
open ClaimCode.Matching (linksAt numbers)
open ClaimCode.Path (fromEnv packed component componentOk)
open ClaimCode.Path.ArithmeticRead (directValid)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n : Nat} {Δ : List (Formula n)} {w g m i j k p d x y : Term n}
set_option maxHeartbeats 1250000

open TreeScan.Travel.Inputs
open Matching (extend)
open Matching.Rebuild (subNumbers subBuild)

/-- Free variables leave the two binder positions used by the launch. -/
def baseWidth (m : Term n) := Term.unary .succ (.unary .succ m)
def arg (j : Term n) := cons .zero (baseWidth j)
def entry (m i : Term n) := arg (.binary .sub m (.unary .succ i))

def entryOk (le : Proof Δ (lower w (baseWidth m))) (lt : Proof Δ (lower m (.unary .succ i))) :
    Proof Δ (expression w (entry m i)) := by
  let r := Term.binary .sub m (.unary .succ i)
  have e := (succAdd (Δ := Δ) r i).eqTrans ((mapOne .succ (addComm r i)).eqTrans
    ((succAdd i r).symmEq.eqTrans lt))
  exact variableOk (extendBound le (incBound (incBound (withinOf e))))

def start : Term n := .numeral Base.Equations.literal
def push (f : Bool) (x y : Term n) := if f then Matching.extend y x else packed x y
def seed := Test.term (start (n := 1))
def step (f : Bool) := Test.term (push f (entry (.var (n := 3) 2) (.var 0)) (.var 1))
def vec (f : Bool) (m i : Term n) := Term.binary (.recNat seed (step f)) i m
def frame (m : Term n) := vec true m m
def tuple (m : Term n) := vec false m m

theorem subVec {l : Nat} (σ : Fin n → Term l) (f : Bool) :
    (vec f m i).subst σ = vec f (m.subst σ) (i.subst σ) := Term.subst_binary _ _ _ _

theorem subEntry {l : Nat} (σ : Fin n → Term l) :
    (entry m i).subst σ = entry (m.subst σ) (i.subst σ) := by
  simp only [entry,arg,baseWidth,cons,Term.subst_binary,Term.subst_unary,Term.subst_zero]

theorem subPush {l : Nat} (σ : Fin n → Term l) (f : Bool) :
    (push f x y).subst σ = push f (x.subst σ) (y.subst σ) := by
  cases f <;> simp only [push,Matching.extend,TupleSyntax.bin,Path.packed,SourceProgram.Checked.combine,
    appCode,cons,Term.subst_binary,Term.subst_one,
    Term.subst_zero,numberSubst,Bool.false_eq_true,ite_false,ite_true]

def initial (f : Bool) (m : Term n) : Proof Δ (.eq (vec f m .zero) start) := by
  let σ : Fin 1 → Term n := Fin.cases m Fin.elim0
  have h := Test.termEq (Δ := Δ) σ start
  rw [start,numberSubst] at h
  exact (Proof.equation (.recZero seed (step f) σ)).eqTrans h

def next (f : Bool) (m i : Term n) :
    Proof Δ (.eq (vec f m (.unary .succ i)) (push f (entry m i) (vec f m i))) := by
  let σ : Fin 1 → Term n := Fin.cases m Fin.elim0
  let ρ : Fin 3 → Term n := Fin.cases i (Fin.cases (vec f m i) σ)
  have h := Test.termEq (Δ := Δ) ρ (push f (entry (.var 2) (.var 0)) (.var 1))
  rw [subPush,subEntry] at h
  exact (Proof.equation (.recSucc seed (step f) σ i)).eqTrans h

def proofSeed (w g : Term n) := row w g (equals start start) 13 .zero
def proofStep (m w g i p : Term n) :=
  Matching.Rebuild.build i w g (vec true m i) (vec false m i) (entry m i) i p

def initCode := Test.term (proofSeed (.var (n := 3) 1) (.var 2))
def nextCode := Test.term (proofStep (.var (n := 5) 2) (.var 3) (.var 4) (.var 0) (.var 1))
def proofAt (m w g i : Term n) :=
  Term.app (.recNat initCode nextCode) (Fin.cases i (Fin.cases m (slots w g)))

theorem subProof {l : Nat} (σ : Fin n → Term l) :
    (proofAt m w g i).subst σ = proofAt (m.subst σ) (w.subst σ) (g.subst σ) (i.subst σ) := by
  unfold proofAt
  rw [Term.subst]
  congr 1
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun h => Fin.elim0 h)))) j <;> rfl

def proofZero (m w g : Term n) : Proof Δ (.eq (proofAt m w g .zero) (proofSeed w g)) := by
  let σ : Fin 3 → Term n := Fin.cases m (slots w g)
  have h := Test.termEq (Δ := Δ) σ (proofSeed (.var 1) (.var 2))
  simp only [proofSeed,Assembly.row,seq,start,equals,cons,Term.subst_binary,Term.subst_zero,
    Term.subst_one,numberSubst] at h
  exact (Proof.equation (.recZero initCode nextCode σ)).eqTrans h

def proofNext (m w g i : Term n) :
    Proof Δ (.eq (proofAt m w g (.unary .succ i)) (proofStep m w g i (proofAt m w g i))) := by
  let σ : Fin 3 → Term n := Fin.cases m (slots w g)
  let ρ : Fin 5 → Term n := Fin.cases i (Fin.cases (proofAt m w g i) σ)
  have h := Test.termEq (Δ := Δ) ρ (proofStep (.var 2) (.var 3) (.var 4) (.var 0) (.var 1))
  simp only [proofStep,subBuild,subVec,subEntry] at h
  exact (Proof.equation (.recSucc initCode nextCode σ i)).eqTrans h


def formed (m w g i : Term n) :=
  Formula.conj (expression w (vec true m i)) (.conj (expression w (vec false m i))
    (Assembly.checked (proofAt m w g i) w g (linksAt (numbers (vec true m i)) (vec false m i) i)))

def moveLinks {f y f' y' : Term n} (i : Term n)
    (hf : Proof Δ (.eq f f')) (hy : Proof Δ (.eq y y')) :
    Proof Δ (.eq (linksAt (numbers f) y i) (linksAt (numbers f') y' i)) :=
  mapThree Matching.tableCode (.refl _) (Path.unaryMove .rightCode
    (Path.unaryMove Aux.Replay.Numeric.bindings hf)) hy

def formedZero (m : Term n) (ctx : Proof Δ (envOk w g)) :
    Proof Δ (formed m w g .zero) := by
  have l := moveExpr (initial true m) (literalOk (Δ := Δ) w)
  have r := moveExpr (initial false m) (literalOk (Δ := Δ) w)
  let h := Matching.Rebuild.nilRow ctx (numbers (vec true m .zero)) (vec false m .zero)
  exact .conjIntro l (.conjIntro r ((mapOne (course Base.proofStep)
    (proofZero m w g)).eqTrans h.check))

def formedNext (ctx : Proof Δ (envOk w g)) (le : Proof Δ (lower w (baseWidth m)))
    (lt : Proof Δ (lower m (.unary .succ i))) (ih : Proof Δ (formed m w g i)) :
    Proof Δ (formed m w g (.unary .succ i)) := by
  have a := entryOk le lt
  have l := moveExpr (next true m i) (Matching.extendedOk ih.conjLeft a)
  have r := moveExpr (next false m i) (appTwo .pairCode a ih.conjRight.conjLeft)
  let o : Row Δ w g (linksAt (numbers (vec true m i)) (vec false m i) i) :=
    ⟨_,ih.conjRight.conjRight⟩
  let h := Matching.Rebuild.extendAll ctx ih.conjLeft ih.conjRight.conjLeft a o
  have e := moveLinks (Δ := Δ) (.unary .succ i) (next true m i) (next false m i)
  exact .conjIntro l (.conjIntro r ((mapOne (course Base.proofStep)
    (proofNext m w g i)).eqTrans (h.cast e.symmEq).check))

def claim (m w g i : Term n) :=
  Formula.imp (envOk w g) (.imp (lower w (baseWidth m)) (.imp (lower m i) (formed m w g i)))

def claimZero (m w g : Term n) : Proof Δ (claim m w g .zero) :=
  .impIntro (.impIntro (.impIntro (formedZero m (.logical (.premise (.succ (.succ .zero)))))))

def claimNext (ih : Proof Δ (claim m w g i)) : Proof Δ (claim m w g (.unary .succ i)) := by
  let U := envOk w g
  let V := lower w (baseWidth m)
  let W := lower m (.unary .succ i)
  have ctx : Proof (W :: V :: U :: Δ) U := .logical (.premise (.succ (.succ .zero)))
  have le : Proof (W :: V :: U :: Δ) V := .logical (.premise (.succ .zero))
  have lt : Proof (W :: V :: U :: Δ) W := .logical (.premise .zero)
  have old := (((PRA.under W (PRA.under V (PRA.under U ih))).impElim ctx).impElim le).impElim
    (withinPrev lt)
  exact .impIntro (.impIntro (.impIntro (formedNext ctx le lt old)))

theorem subClaim {l : Nat} (σ : Fin n → Term l) :
    (claim m w g i).subst σ = claim (m.subst σ) (w.subst σ) (g.subst σ) (i.subst σ) := by
  simp only [claim,envOk,lower,baseWidth,formed,expression,Assembly.checked,seq,cons,linksAt,subNumbers,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_ternary,subVec,subProof,Term.subst_one]

def proveClaim (m w g i : Term n) : Proof Δ (claim m w g i) := by
  let A := claim (rise m) (rise w) (rise g) (.var 0)
  have r : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp (.eq _ _) (.imp (.eq _ _)
      (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))))) ?_ ?_
    · simp only [A,Formula.instantiate,subClaim,dropRise,Term.subst,Fin.cases_zero]
      exact claimZero m w g
    · simp only [A,atSuccessor,subClaim,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (claimNext (i := .var 0) (w := rise w) (g := rise g) (m := rise m)
        (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,subClaim,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i r

def vectors (ctx : Proof Δ (envOk w g)) (le : Proof Δ (lower w (baseWidth m))) :
    Proof Δ (formed m w g m) :=
  (((proveClaim m w g m).impElim ctx).impElim le).impElim (withinOf (addZero _))

def matched (ctx : Proof Δ (envOk w g)) (le : Proof Δ (lower w (baseWidth m))) :
    Row Δ w g (linksAt (numbers (frame m)) (tuple m) m) :=
  ⟨_,(vectors ctx le).conjRight.conjRight⟩

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.Root
