import TimeTravelZF.CertificateSessionMinimumContextPort

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.ContextCode
open Program PRLogic PRA Scan Assembly HistoryInduction
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement
open TreeScan.Travel.Inputs
open Template (HistoryRow)
variable {n m : Nat} {L : Language} {Δ : List (Formula n)}
set_option maxHeartbeats 650000
set_option maxRecDepth 6500
set_option pp.maxSteps 180

/-- One code variable carries the fixed inputs, and the other is the step index. -/
structure Loop where
  requirement : Formula 1
  width : Term 1
  context : Term 1
  count : Term 1
  conclusion : Term 2

namespace Loop
variable (P : Loop) {z i j t : Term n}
def single (z : Term n) : Fin 1 → Term n := Fin.cases z Fin.elim0
def pair (z i : Term n) : Fin 2 → Term n := Fin.cases z (single i)

def needs (z : Term n) := P.requirement.subst (single z)
def size (z : Term n) := P.width.subst (single z)
def env (z : Term n) := P.context.subst (single z)
def limit (z : Term n) := P.count.subst (single z)
def result (z i : Term n) := P.conclusion.subst (pair z i)

theorem oneSub (σ : Fin n → Term m) :
    (fun i => (single z i).subst σ) = single (z.subst σ) := by
  funext j
  refine Fin.cases ?_ (fun k => Fin.elim0 k) j
  rfl

theorem twoSub (σ : Fin n → Term m) :
    (fun j => (pair z i j).subst σ) = pair (z.subst σ) (i.subst σ) := by
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)) j <;> rfl

theorem needSub (σ : Fin n → Term m) :
    (P.needs z).subst σ = P.needs (z.subst σ) := by
  rw [needs,Specialize.formulaComp,oneSub]
  rfl

theorem sizeSub (σ : Fin n → Term m) :
    (P.size z).subst σ = P.size (z.subst σ) := by
  rw [size,Specialize.termComp,oneSub]
  rfl

theorem envSub (σ : Fin n → Term m) :
    (P.env z).subst σ = P.env (z.subst σ) := by
  rw [env,Specialize.termComp,oneSub]
  rfl

theorem limitSub (σ : Fin n → Term m) :
    (P.limit z).subst σ = P.limit (z.subst σ) := by
  rw [limit,Specialize.termComp,oneSub]
  rfl

theorem resultSub (σ : Fin n → Term m) :
    (P.result z i).subst σ = P.result (z.subst σ) (i.subst σ) := by
  rw [result,Specialize.termComp,twoSub]
  rfl

def X : Term 2 := .var 0
def I : Term 2 := .var 1
def First (L : Language) :=
  HistoryRow L [P.needs X] (P.size X) (P.env X) (P.result X .zero)
def Later (L : Language) :=
  HistoryRow L [lower (P.limit X) (.unary .succ I),P.needs X] (P.size X) (P.env X)
    (arrow (P.result X I) (P.result X (.unary .succ I)))

variable {P}

def beginAt (b : P.First L) (h : Proof Δ (P.needs z)) :
    Proof Δ ((rules L).ok (b.code.subst (pair z .zero)) (P.size z) (P.env z) (P.result z .zero)) := by
  have law := Specialize.closed (Δ := Δ) (pair z .zero)
    (show Proof [] (.imp (P.needs X) ((rules L).ok b.code (P.size X) (P.env X) (P.result X .zero)))
      from .impIntro b.check)
  change Proof Δ (.imp ((P.needs X).subst _)
    (.eq ((Scan.read (rules L).scanner b.code).subst _)
      ((seq (P.size X) (P.env X) (P.result X .zero)).subst _))) at law
  simp only [needSub,Scan.read,seq,Pattern.substCons,Term.subst_unary,sizeSub,envSub,resultSub,
    Term.subst_zero,X,Term.subst] at law
  exact law.impElim h

def advanceAt (s : P.Later L) (h : Proof Δ (P.needs z))
    (lt : Proof Δ (lower (P.limit z) (.unary .succ i))) :
    Proof Δ ((rules L).ok (s.code.subst (pair z i)) (P.size z) (P.env z)
      (arrow (P.result z i) (P.result z (.unary .succ i)))) := by
  have law := Specialize.closed (Δ := Δ) (pair z i)
    (show Proof [] (.imp (P.needs X) (.imp (lower (P.limit X) (.unary .succ I))
      ((rules L).ok s.code (P.size X) (P.env X) (arrow (P.result X I) (P.result X (.unary .succ I))))))
      from .impIntro (.impIntro s.check))
  change Proof Δ (.imp ((P.needs X).subst _) (.imp ((lower (P.limit X) (.unary .succ I)).subst _)
    (.eq ((Scan.read (rules L).scanner s.code).subst _)
      ((seq (P.size X) (P.env X) (arrow (P.result X I) (P.result X (.unary .succ I)))).subst _)))) at law
  simp only [needSub,lower,Formula.subst,Scan.read,seq,arrow,Pattern.substCons,Pattern.substNum,
    Term.subst_binary,Term.subst_unary,sizeSub,envSub,limitSub,resultSub,X,I,Term.subst] at law
  exact (law.impElim h).impElim lt

def first (b : P.First L) := Test.term (b.code.subst (pair (.var (n := 1) 0) .zero))
def step (s : P.Later L) :=
  let σ := pair (.var (n := 3) 2) (.var 0)
  Test.term (MP.code (P.result (.var 2) (.var 0)) (s.code.subst σ) (.var 1))
def build (b : P.First L) (s : P.Later L) (z i : Term n) :=
  Term.binary (Program.recNat (first b) (step s)) i z

def beginEq (b : P.First L) (s : P.Later L) (z : Term n) :
    Proof Δ (.eq (build b s z .zero) (b.code.subst (pair z .zero))) := by
  have h := Test.termEq (Δ := Δ) (single z) (b.code.subst (pair (.var 0) .zero))
  rw [Specialize.termComp,twoSub,Term.subst_zero] at h
  exact Proof.eqTrans (.equation (.recZero (first b) (step s) (single z))) h

def advanceEq (b : P.First L) (s : P.Later L) (z i : Term n) :
    Proof Δ (.eq (build b s z (.unary .succ i))
      (MP.code (P.result z i) (s.code.subst (pair z i)) (build b s z i))) := by
  let σ : Fin 3 → Term n := Fin.cases i (Fin.cases (build b s z i) (single z))
  have h := Test.termEq (Δ := Δ) σ (MP.code (P.result (.var 2) (.var 0))
    (s.code.subst (pair (.var 2) (.var 0))) (.var 1))
  simp only [MP.code,Pattern.substCons,Pattern.substNum,resultSub,Specialize.termComp,twoSub,
    Term.subst] at h
  exact Proof.eqTrans (.equation (.recSucc (first b) (step s) (single z) i)) h

def checked (b : P.First L) (s : P.Later L) (z i : Term n) :=
  Formula.eq (Scan.read (rules L).scanner (build b s z i))
    (seq (P.size z) (P.env z) (P.result z i))

def start (b : P.First L) (s : P.Later L) (h : Proof Δ (P.needs z)) :
    Proof Δ (checked b s z .zero) :=
  (mapOne (course (Scan.step (rules L).scanner)) (beginEq b s z)).eqTrans (beginAt b h)

def next (b : P.First L) (s : P.Later L) (h : Proof Δ (P.needs z))
    (lt : Proof Δ (lower (P.limit z) (.unary .succ i)))
    (hist : Proof Δ (checked b s z i)) :
    Proof Δ (checked b s z (.unary .succ i)) := by
  have a := advanceAt s h lt
  let rule : HistoryRow L Δ (P.size z) (P.env z) (arrow (P.result z i) (P.result z (.unary .succ i))) :=
    ⟨_,a⟩
  let prev : HistoryRow L Δ (P.size z) (P.env z) (P.result z i) := ⟨_,hist⟩
  exact (mapOne (course (Scan.step (rules L).scanner)) (advanceEq b s z i)).eqTrans (rule.apply prev).check

theorem subChecked (b : P.First L) (s : P.Later L) (σ : Fin n → Term m) :
    (checked b s z i).subst σ = checked b s (z.subst σ) (i.subst σ) := by
  simp only [checked,Formula.subst,Scan.read,build,Term.subst_unary,Term.subst_binary,seq,
    Pattern.substCons,sizeSub,envSub,resultSub]

def run (b : P.First L) (s : P.Later L) (qf : QuantifierFree P.requirement)
    (h : Proof Δ (P.needs z)) (le : Proof Δ (lower (P.limit z) i)) :
    Proof Δ (checked b s z i) := by
  let A := Formula.imp (P.needs (rise z)) (.imp (lower (P.limit (rise z)) (.var 0))
    (checked b s (rise z) (.var 0)))
  have u : Proof Δ (.all A) := by
    refine .induction A (.imp (Specialize.free _ qf) (.imp (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,Formula.subst,needSub,lower,Term.subst_binary,limitSub,
        subChecked,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (start b s (.logical (.premise (.succ .zero)))))
    · simp only [A,atSuccessor,Formula.subst,needSub,lower,Term.subst_binary,limitSub,
        subChecked,stepRise,Term.subst,Fin.cases_zero]
      refine .impIntro (.impIntro (.impIntro (next b s (.logical (.premise (.succ .zero)))
        (.logical (.premise .zero)) ?_)))
      exact .impElim (.impElim (.logical (.premise (.succ (.succ .zero))))
        (.logical (.premise (.succ .zero)))) (withinPrev (.logical (.premise .zero)))
  have atIndex := Proof.allElim i u
  simp only [A,Formula.instantiate,Formula.subst,needSub,lower,Term.subst_binary,limitSub,
    subChecked,dropRise,Term.subst,Fin.cases_zero] at atIndex
  exact (atIndex.impElim h).impElim le

def finish (b : P.First L) (s : P.Later L) (qf : QuantifierFree P.requirement)
    (h : Proof Δ (P.needs z)) :
    HistoryRow L Δ (P.size z) (P.env z) (P.result z (P.limit z)) :=
  ⟨_,run b s qf h (withinOf (addZero _))⟩

open Uniform (hypotheses)

theorem lengthExpr {f : Term 2 → Term 2} (h : Expressible f) :
    Expressible (fun x => P.limit (f x)) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨P.limit a,fun x => by rw [limitSub,ha]⟩

def batch (b : P.First L) (s : P.Later L) (qf : QuantifierFree P.requirement)
    {f G A : Term 2 → Term 2} {w : Term 2} (expr : Expressible f)
    (h : ∀ x, Proof hypotheses (P.needs (f x)))
    (hw : ∀ x, Proof hypotheses (.eq (P.size (f x)) w))
    (hg : ∀ x, Proof hypotheses (.eq (P.env (f x)) (G x)))
    (ha : ∀ x, Proof hypotheses (.eq (P.result (f x) (P.limit (f x))) (A x))) :
    Batch L w G A where
  code x := build b s (f x) (P.limit (f x))
  expr := Expressible.binary _ (lengthExpr expr) expr
  check x := (run b s qf (h x) (withinOf (addZero _))).eqTrans
    (mapTwo .nodeCode (hw x) (mapTwo .nodeCode (hg x) (ha x)))

end Loop
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.ContextCode
