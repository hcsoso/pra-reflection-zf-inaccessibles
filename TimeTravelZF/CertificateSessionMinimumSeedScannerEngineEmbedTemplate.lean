import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineEmbedValue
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
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
variable {p q a b : Term n}
open TreeScan.Travel.Inputs (Test.code Test.correct)
open BodyInduction (Closed holds)

namespace Embed
open TreeScan
open ZF.Bisimulation
open Inaccessible

open SourceProgram.Checked (run runMove runOk tagEq pairEq taggedAt pairedAt ok tagOk pairOk)
open SourceProgram (literal)
open Translation (leftAt rightAt)

def context (z : Term n) := envOk (fst z) (snd z)
def goal (x : Term n) := equals (run (shape x)) (target (embedded x))
def ready (z x p : Term n) := Assembly.checked p (fst z) (snd z) (goal x)
def need (z x y p q : Term n) (j : Nat) :=
  Formula.conj (context z)
    (if j < 2 then context z else if j = 3 then .conj (ready z x p) (ready z y q)
      else ready z x p)
def node (j : Nat) (x y : Term n) :=
  cons (.numeral j) (if j = 2 ∨ j = 4 then x else pair x y)
def liftChild (h : Proof Δ (ready z x p)) :
    Value Δ (fst z) (snd z) (shape x) (embedded x) :=
  ⟨shapeOk _,runOk _ (shapeOk _),numeralOk _ _,_,h⟩

def conclude {s : Term n} (l : Value Δ w g a y)
    (e : Proof Δ (.eq (shape s) a)) (r : Proof Δ (.eq (embedded s) y)) :
    Row Δ w g (goal s) :=
  (cast l.link (runMove e.symmEq) (mapOne Target.numerals r.symmEq)).row

def law (j : Fin 5) (z x y p q : Term n) (h : Proof Δ (need z x y p q j.val)) :
    Row Δ (fst z) (snd z) (goal (node j.val x y)) := by
  have c := h.conjLeft
  match j with
  | ⟨0,_⟩ =>
    have a := pairAt c (literalAt c x) (literalAt c y)
    exact conclude (tagAt c 0 a) (branch0 _ _) (TreeScan.Rename.embedAtom 0 (by decide) x y)
  | ⟨1,_⟩ =>
    have a := pairAt c (literalAt c x) (literalAt c y)
    exact conclude (tagAt c 1 a) (branch1 _ _) (TreeScan.Rename.embedAtom 1 (by decide) x y)
  | ⟨2,_⟩ =>
    have a := liftChild (z := z) (x := x) (p := p) h.conjRight
    exact conclude (tagAt c 8 a) (branch2 _) (embedNeg x)
  | ⟨3,_⟩ =>
    have t : Proof Δ (.conj (ready z x p) (ready z y q)) := h.conjRight
    have a := pairAt c (liftChild t.conjLeft) (liftChild t.conjRight)
    exact conclude (tagAt c 9 a) (branch3 _ _) (embedJoin x y)
  | ⟨4,_⟩ =>
    have a := liftChild (z := z) (x := x) (p := p) h.conjRight
    exact conclude (tagAt c 10 a) (branch4 _) (embedExists x)

def template (j : Fin 5) :
    Row [need (.var (n := 5) 0) (.var 1) (.var 2) (.var 3) (.var 4) j.val]
      (fst (.var 0)) (snd (.var 0)) (goal (node j.val (.var 1) (.var 2))) :=
  law j _ _ _ _ _ (.logical (.premise .zero))

def vec5 (z x y p q : Term n) : Fin 5 → Term n :=
  Fin.cases z (Fin.cases x (Fin.cases y (Fin.cases p (Fin.cases q Fin.elim0))))

theorem substGoal (σ : Fin n → Term r) :
    (goal x).subst σ = goal (x.subst σ) := by
  simp only [goal,equals,shape,embedded,SourceProgram.Checked.run,SourceProgram.Checked.args0,appCode,zeroCode,
    Inaccessible.Deduction.Permanent.Merge.Reserve.History.numberSubst,SourceProgram.Checked.AllowanceRead.target,cons,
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



end Embed
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
