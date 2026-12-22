import TimeTravelZF.CertificateSessionMinimumSeedFieldReduction
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.ContextCode
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel (fst snd pair)
open PathFold.Packed
open Uniform (hypotheses admissible)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Pattern (Slots)
variable {m : Nat} {w g t a : Term 2} {σ : Slots 2 m} {S : Slot 2}
set_option maxHeartbeats 450000
set_option maxRecDepth 4000

/- Run a deduction once with a free context, then specialize its code at every stack. -/
def shrink : Fin 2 → Term 2 := slots (fst (.var 0)) (snd (.var 0))
def expand (g : Term 2) : Fin 2 → Term 2 := slots (pair (.var 0) (.var 1)) g
def source := admissible (Term.var (n := 2) 0) (.var 1)
def assumptions (w : Term 2) :=
  [envOk (w.subst shrink) (.var 1),source.subst shrink]

def localize {A : Formula 2} (w : Term 2) (h : Proof hypotheses A) :
    Proof (assumptions w) (A.subst shrink) :=
  (Specialize.closed shrink (show Proof [] (.imp source A) from .impIntro h)).impElim
    (.logical (.premise (.succ .zero)))

def symbols (w : Term 2) (ok : S.Good hypotheses) :
    (Rename.slot shrink S).Good (assumptions w) := by
  intro i
  have h := localize w (ok i)
  simp only [symbolOk,Formula.subst,Term.subst_binary,Pattern.substNum,Term.subst_one] at h
  exact h

def valid (v : Admissible hypotheses σ w) :
    Admissible (assumptions w) (direct (fun i => (σ 0 i).subst shrink)) (w.subst shrink) := by
  apply directValid
  intro i
  have h := localize w (v.valid 0 i)
  simp only [expression,Formula.subst,Term.subst_binary,Term.subst_one] at h
  exact h

def unpack (g : Term 2) :
    Vector.Equal hypotheses (fun i => (shrink i).subst (expand g)) Term.var := by
  intro i
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)) i
  · simp only [shrink,slots,Fin.cases_zero,fst,Term.subst_unary]
    exact pairFields.left _ _
  · simp only [shrink,slots,Fin.cases_succ,Fin.cases_zero,snd,Term.subst_unary]
    exact pairFields.right _ _

def recover (t g : Term 2) :
    Proof hypotheses (.eq ((t.subst shrink).subst (expand g)) t) := by
  rw [Specialize.termComp]
  have h := (unpack g).term t
  rw [Term.subst_var] at h
  exact h

def restore (h : Proof hypotheses (envOk w g))
    (p : Proof (assumptions w) (.eq t (seq (w.subst shrink) (.var 1) (a.subst shrink)))) :
    Proof hypotheses (.eq (t.subst (expand g)) (seq w g a)) := by
  have law : Proof [] (.imp (source.subst shrink) (.imp (envOk (w.subst shrink) (.var 1))
      (.eq t (seq (w.subst shrink) (.var 1) (a.subst shrink))))) := .impIntro (.impIntro p)
  have q := Specialize.closed (Δ := hypotheses) (expand g) law
  have orig : Proof hypotheses ((source.subst shrink).subst (expand g)) := by
    rw [Specialize.formulaComp]
    exact (unpack g).symm.formula (A := source) (.eq _ _) (by
      rw [Formula.subst_var]
      exact .logical (.premise .zero))
  have r := q.impElim orig
  simp only [envOk,seq,Formula.subst,Pattern.substCons,Term.subst_binary,Term.subst_one] at r
  have e := recover w g
  have j := r.impElim ((mapTwo Context.valid (.refl g) e).eqTrans h)
  exact j.eqTrans (mapTwo .nodeCode e (mapTwo .nodeCode (.refl _) (recover a g)))

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.ContextCode
