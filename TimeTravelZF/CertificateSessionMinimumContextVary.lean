import TimeTravelZF.CertificateSessionMinimumContextStacks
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

namespace Vary
open HistoryInduction
variable {L : Language} {xs c b : Term 2}

def inputs : Fin 3 → Term 2 := Fin.cases (shrink 0)
  (Fin.cases (shrink 1) (Fin.cases (.var 1) Fin.elim0))

def resolve (u : Term 3) (xs : Term 2) :
    Proof hypotheses (.eq ((u.subst inputs).subst (expand xs)) (u.subst (bind xs))) := by
  rw [Specialize.termComp]
  apply Vector.Equal.term
  exact Fin.cases (unpack xs 0) (Fin.cases (unpack xs 1) (Fin.cases (.refl _) (fun i => Fin.elim0 i)))

def guarded (U : Slot 3) : Slot 2 :=
  let T := Rename.slot inputs U
  { T with symbols := fun i => RootCode.guardThree (T.symbols i) }

def good (U : Slot 3) {Δ : List (Formula 2)} : (guarded U).Good Δ :=
  fun _ => RootCode.guardThreeOk _

def matchSlot (U : Slot 3) (xs : Term 2) (ok : (Rename.slot (bind xs) U).Good hypotheses) :
    Slot.Agreement hypotheses (Rename.slot (expand xs) (guarded U)) (Rename.slot (bind xs) U) where
  arity := rfl
  symbols i := by
    change Proof hypotheses (.eq ((RootCode.guardThree ((U.symbols i).subst inputs)).subst (expand xs))
      ((U.symbols i).subst (bind xs)))
    simp only [RootCode.guardThree,RootCode.guardTerm,Term.subst_ternary,Term.subst_binary,
      Pattern.substNum]
    have e := resolve (U.symbols i) xs
    exact (RootCode.yes _ _ ((mapTwo Symbol.valid e (.refl _)).eqTrans (ok i))).eqTrans e
  unary i := resolve (U.unarySymbols i) xs

def premises (g w : Term 2) :=
  [envOk (w.subst shrink) g,source.subst shrink]

def localize (g : Term 2) {A : Formula 2} (w : Term 2) (h : Proof hypotheses A) :
    Proof (premises g w) (A.subst shrink) :=
  (Specialize.closed shrink (show Proof [] (.imp source A) from .impIntro h)).impElim
    (.logical (.premise (.succ .zero)))

def valid (g : Term 2) (v : Admissible hypotheses σ w) :
    Admissible (premises g w) (direct (fun i => (σ 0 i).subst shrink)) (w.subst shrink) := by
  apply directValid
  intro i
  have h := localize g w (v.valid 0 i)
  simp only [expression,Formula.subst,Term.subst_binary,Term.subst_one] at h
  exact h


def instantiate (h : Proof hypotheses (envOk w g))
    (e : Proof hypotheses (.eq (b.subst (expand xs)) g))
    (p : Proof (premises b w) (.eq t (seq (w.subst shrink) c a))) :
    Proof hypotheses (.eq (t.subst (expand xs)) (seq w (c.subst (expand xs)) (a.subst (expand xs)))) := by
  have law : Proof [] (.imp (source.subst shrink) (.imp (envOk (w.subst shrink) b)
      (.eq t (seq (w.subst shrink) c a)))) := .impIntro (.impIntro p)
  have q := Specialize.closed (Δ := hypotheses) (expand xs) law
  have orig : Proof hypotheses ((source.subst shrink).subst (expand xs)) := by
    rw [Specialize.formulaComp]
    exact (unpack xs).symm.formula (A := source) (.eq _ _) (by
      rw [Formula.subst_var]
      exact .logical (.premise .zero))
  have r := q.impElim orig
  simp only [envOk,seq,Formula.subst,Pattern.substCons,Term.subst_binary,Term.subst_one] at r
  have eq := recover w xs
  exact (r.impElim ((mapTwo Context.valid e eq).eqTrans h)).eqTrans
    (mapTwo .nodeCode eq (.refl _))

theorem stackSub (S : Slot 2) (σ : Slots 2 m) (g : Term 2) (Γ : List (Formula m)) (xs : Term 2) :
    (S.language.stack σ g Γ).subst (expand xs) =
      (Rename.slot (expand xs) S).language.stack (Pattern.replace (expand xs) σ)
        (g.subst (expand xs)) Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    change (cons (S.form σ A) (S.language.stack σ g Γ)).subst _ = _
    rw [Pattern.substCons,Rename.subForm,ih]
    rfl

def align (v : Admissible hypotheses σ w) (xs : Term 2) (d : Nat) (i : Fin m) :
    Proof hypotheses (.eq (Pattern.replace (expand xs)
      (direct (fun j => (σ 0 j).subst shrink)) d i) (σ d i)) := by
  rw [Rename.subDirect]
  apply Proof.eqTrans _ (aligned v d i)
  cases d with
  | zero => exact recover _ _
  | succ j => exact mapTwo _ (.refl _) (recover _ _)

end Vary

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.ContextCode
