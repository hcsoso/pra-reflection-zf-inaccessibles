import TimeTravelZF.CertificateSessionMinimumBodyAllowance
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.BodyInduction
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel (fst snd pair)
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b i r m : Term n}
set_option maxHeartbeats 260000
set_option maxRecDepth 6000

variable {P : Program 2}

open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Script.Scan (needLive)

def entry (s : Program 3) (x r b : Term n) :=
  Term.binary (paramCourse s) (Travel.pair x r) b

structure Spec where
  ar : Program 1
  weight : Program 1
  s : Program 3
  out : Program 2

namespace Spec
variable (c : Spec) {u v d : Term n}
def result (m r x : Term n) := holds c.out (fst m) (entry c.s x r (snd m))
def claim (m r x : Term n) := Formula.imp (nonzeroTerm (.unary c.ar x))
  (.imp (Internal.lower r (.unary c.weight x)) (c.result m r x))
def template := c.claim (.var (n := 2) 1) (snd (.var 0)) (fst (.var 0))
def test := Descent.normalize (Travel.Inputs.Test.code c.template)
def prior (i m : Term n) := Prefix.below c.test i m
theorem plain : QuantifierFree c.template :=
  .imp (.imp (.eq _ _) .falsum) (.imp (.eq _ _) (.eq _ _))
theorem instanceEq (i m : Term n) :
    c.template.subst (slots i m) = c.claim m (snd i) (fst i) := by
  simp only [template,claim,result,holds,entry,fst,snd,Travel.pair,Internal.lower,
    nonzeroTerm,Formula.neg,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst_one,Term.subst,slots,Fin.cases_zero]
  rfl
def encode (h : Proof Δ (c.claim m (snd i) (fst i))) : Proof Δ (Prefix.holds c.test i m) := by
  rw [← c.instanceEq] at h
  exact Descent.give ((correct (slots i m) c.plain).give h)
def decode (h : Proof Δ (Prefix.holds c.test i m)) : Proof Δ (c.claim m (snd i) (fst i)) := by
  rw [← c.instanceEq]
  exact (correct (slots i m) c.plain).take (Descent.take h)
def extract (h : Proof Δ (Prefix.holds c.test (Travel.pair x r) m))
    (ok : Proof Δ (nonzeroTerm (.unary c.ar x)))
    (fit : Proof Δ (Internal.lower r (.unary c.weight x))) : Proof Δ (c.result m r x) := by
  have l := pairFields.left (Γ := Δ) x r
  have t := pairFields.right (Γ := Δ) x r
  have ih := (c.decode h).impElim (liveEq (mapOne c.ar l.symmEq) ok)
  exact move (mapTwo (paramCourse c.s) (mapTwo .pairCode l.symmEq t.symmEq) (.refl _))
    (ih.impElim (replaceBound t.symmEq (mapOne c.weight l.symmEq) fit))
def usePrior (h : Proof Δ (c.prior i m))
    (lt : Proof Δ (Internal.lower i (.unary .succ (Travel.pair x r))))
    (ok : Proof Δ (nonzeroTerm (.unary c.ar x)))
    (fit : Proof Δ (Internal.lower r (.unary c.weight x))) : Proof Δ (c.result m r x) :=
  c.extract (Prefix.get _ h lt) ok fit

def Case (m d x : Term n) := ∀ {Γ : List (Formula n)},
  Proof Γ (c.prior (Travel.pair x d) m) → Proof Γ (nonzeroTerm (.unary c.ar x)) →
  Proof Γ (Internal.lower d (.unary c.weight x)) → Proof Γ (c.result m d x)

def changeCase (e : Proof Δ (.eq x y))
    (h : Proof Δ (c.prior (Travel.pair x d) m))
    (ok : Proof Δ (nonzeroTerm (.unary c.ar x)))
    (fit : Proof Δ (Internal.lower d (.unary c.weight x)))
    (r : c.Case m d y) : Proof Δ (c.result m d x) :=
  move (mapTwo (paramCourse c.s) (mapTwo .pairCode e (.refl _)) (.refl _))
    (r (liveEq (mapTwo (Prefix.before c.test) (mapTwo .pairCode e (.refl d)) (.refl m)) h)
      (liveEq (mapOne c.ar e) ok) (replaceBound (.refl _) (mapOne c.weight e) fit))

open Descent (bump bumpZero bumpNext)
def dispatch (j : Nat) (tag x : Term n)
    (yes : c.Case m d (cons (.numeral j) x))
    (no : c.Case m d (cons (Nat.repeat (Term.unary .succ) (j+1) (.unary .pred tag)) x)) :
    c.Case m d (cons (Nat.repeat (Term.unary .succ) j tag) x) := by
  intro Γ h ok fit
  refine casesOf (zeroCases tag) ?_ ?_
  · have e : Proof (.eq tag .zero :: Γ) (.eq tag .zero) := .logical (.premise .zero)
    have v := bump j e
    rw [bumpZero] at v
    exact c.changeCase (mapTwo .nodeCode v (.refl x)) (PRA.under _ h) (PRA.under _ ok) (PRA.under _ fit) yes
  · let E := Formula.eq tag (.unary .succ (.unary .pred tag))
    have e : Proof (E :: Γ) E := .logical (.premise .zero)
    have v := bump j e
    rw [bumpNext] at v
    exact c.changeCase (mapTwo .nodeCode v (.refl x)) (PRA.under _ h) (PRA.under _ ok) (PRA.under _ fit) no

def impossible (bad : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (.unary c.ar x) .zero)) :
    c.Case m d x := fun _ ok _ => .absurd (.impElim ok bad)

def unpack (j : Nat) (x : Term n) (r : ∀ a b : Term n, c.Case m d (Translation.split (.numeral j) a b)) :
    c.Case m d (cons (.numeral j) x) := by
  intro Γ h ok fit
  exact c.changeCase (mapTwo .nodeCode (.refl _) (PairRange.allPairs x).symmEq) h ok fit (r _ _)


def Nodes := ∀ {j : Nat} (m d tag x : Term j), c.Case m d (cons tag x)
def step (zero : ∀ {j : Nat} {Γ : List (Formula j)}, Proof Γ (.eq (.unary c.ar .zero) .zero))
    (nodes : c.Nodes) : Prefix.Step c.test := by
  intro j Γ i m h
  let x := fst i
  let r := snd i
  let E := nonzeroTerm (.unary c.ar x)
  let F := Internal.lower r (.unary c.weight x)
  have ok : Proof (F :: E :: Γ) E := .logical (.premise (.succ .zero))
  have fit : Proof (F :: E :: Γ) F := .logical (.premise .zero)
  have nz : Proof (F :: E :: Γ) (nonzeroTerm x) :=
    .impIntro (.impElim (PRA.under _ ok)
      ((mapOne c.ar (.logical (.premise .zero))).eqTrans zero))
  have prior := liveEq (mapTwo (Prefix.before c.test) (PairRange.allPairs i).symmEq
    (.refl m)) h
  exact c.encode (.impIntro (.impIntro (c.changeCase (PairRange.nonempty nz).symmEq
    (PRA.under F (PRA.under E prior)) ok fit (nodes _ _ _ _))))

def prove (step : Prefix.Step c.test) (z b : Term n)
    (ok : Proof Δ (nonzeroTerm (.unary c.ar x)))
    (fit : Proof Δ (Internal.lower r (.unary c.weight x))) :
    Proof Δ (holds c.out z (entry c.s x r b)) :=
  (mapTwo c.out (pairFields.left z b).symmEq
    (mapTwo (paramCourse c.s) (.refl _) (pairFields.right z b).symmEq)).eqTrans
      (c.extract (Prefix.run c.test step _ _) ok fit)

end Spec

end TimeTravelZF.Arithmetic.Certificate.BodyInduction
