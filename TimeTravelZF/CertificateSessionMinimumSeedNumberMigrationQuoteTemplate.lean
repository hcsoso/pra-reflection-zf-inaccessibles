import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteShape
import TimeTravelZF.CertificateSessionMinimumSeedDenotationSum
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (Row pairMove)
open SourceProgram.Checked.AllowanceRead (target)
open AnswerCode.Route.Service (numeralStep)
set_option maxRecDepth 9000
set_option maxHeartbeats 300000
set_option pp.maxSteps 85
variable {n m r : Nat} {Δ : List (Formula n)} {w g x y z : Term n}
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Agreement hiding project
open Scan.MP
open SeedDenotation (tagEq pairEq)
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open Matrix (shape)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
variable {p q a b : Term n}

namespace Shape
def context (z : Term n) := envOk (fst z) (snd z)
def goal (x : Term n) := equals (shape x) (target x)
def ready (z x p : Term n) := Assembly.checked p (fst z) (snd z) (goal x)
def need (z x y p q : Term n) (j : Nat) :=
  Formula.conj (context z)
    (if j < 2 then context z else if j = 3 then .conj (ready z x p) (ready z y q)
      else ready z x p)
def node (j : Nat) (x y : Term n) :=
  cons (.numeral j) (if j = 2 ∨ j = 4 then x else pair x y)
def liftChild (h : Proof Δ (ready z x p)) :
    Link Δ (fst z) (snd z) (shape x) (target x) :=
  ⟨Matrix.valid _ _,numeralOk _ _,_,h⟩

def law (j : Fin 5) (z x y p q : Term n) (h : Proof Δ (need z x y p q j.val)) :
    Row Δ (fst z) (snd z) (goal (node j.val x y)) := by
  have c := h.conjLeft
  match j with
  | ⟨0,_⟩ =>
    have a := join c (same c (numeralOk _ x)) (same c (numeralOk _ y))
    exact (cast (tag c 0 a) (branch0 _ _).symmEq (.refl _)).row
  | ⟨1,_⟩ =>
    have a := join c (same c (numeralOk _ x)) (same c (numeralOk _ y))
    exact (cast (tag c 1 a) (branch1 _ _).symmEq (.refl _)).row
  | ⟨2,_⟩ =>
    have a := liftChild (z := z) (x := x) (p := p) h.conjRight
    exact (cast (tag c 2 a) (branch2 _).symmEq (.refl _)).row
  | ⟨3,_⟩ =>
    have t : Proof Δ (.conj (ready z x p) (ready z y q)) := h.conjRight
    have a := join c (liftChild t.conjLeft) (liftChild t.conjRight)
    exact (cast (tag c 3 a) (branch3 _ _).symmEq (.refl _)).row
  | ⟨4,_⟩ =>
    have a := liftChild (z := z) (x := x) (p := p) h.conjRight
    exact (cast (tag c 4 a) (branch4 _).symmEq (.refl _)).row

def template (j : Fin 5) :
    Row [need (.var (n := 5) 0) (.var 1) (.var 2) (.var 3) (.var 4) j.val]
      (fst (.var 0)) (snd (.var 0)) (goal (node j.val (.var 1) (.var 2))) :=
  law j _ _ _ _ _ (.logical (.premise .zero))

def vec5 (z x y p q : Term n) : Fin 5 → Term n :=
  Fin.cases z (Fin.cases x (Fin.cases y (Fin.cases p (Fin.cases q Fin.elim0))))

theorem substGoal (σ : Fin n → Term r) :
    (goal x).subst σ = goal (x.subst σ) := by
  simp only [goal,equals,shape,SourceProgram.Checked.AllowanceRead.target,cons,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero]

theorem substReady (σ : Fin n → Term r) :
    (ready z x p).subst σ = ready (z.subst σ) (x.subst σ) (p.subst σ) := by
  simp only [ready,Assembly.checked,seq,Formula.subst,cons,fst,snd,Term.subst_binary,
    Term.subst_unary,substGoal]

def run (j : Fin 5) (h : Proof Δ (need z x y p q j.val)) :
    Proof Δ (ready z (node j.val x y) (.app (template j).programOf (vec5 z x y p q))) := by
  have e := (template j).runAt (vec5 z x y p q) (Δ := Δ) (by
    simp only [need,Formula.subst,apply_ite (Formula.subst _),substReady,context,envOk,fst,snd,
      Term.subst_binary,Term.subst_unary,Term.subst_one]
    exact h)
  rw [substGoal] at e
  simp only [node,cons,pair,fst,snd,Term.subst_unary,Term.subst_binary,Pattern.substNum,apply_ite (Term.subst _)] at e
  simp only [node,cons,pair]
  exact e

end Shape
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote