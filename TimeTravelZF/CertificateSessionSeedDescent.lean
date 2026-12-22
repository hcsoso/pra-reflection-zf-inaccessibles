import TimeTravelZF.CertificateFormInduction

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDescent
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}

open Descent (normalize give take source depth keyEq bump bumpNext bumpZero)
open TreeScan.Travel (fst pair)
set_option maxHeartbeats 550000

structure Spec where
  ar : Program 1
  check : Program 3


/-- The extra argument of the prefix recursion stores both the free-variable
    bound and arbitrary fixed compilation data, such as the full input formula. -/
def room (m d : Term n) := Term.binary .add (fst m) d

namespace Spec
variable (c : Spec)

def output (m d x : Term n) :=
  Formula.eq (.ternary c.check m d x) .one
def claim (m d x : Term n) :=
  Formula.imp (Bounds.valid c.ar (room m d) x) (c.output m d x)
def onIndex (i m : Term n) :=
  Formula.imp (.eq (.binary Indexed.address (source i) (depth i)) i)
    (c.claim m (depth i) (source i))
def template := c.onIndex (.var (n := 2) 0) (.var 1)
def test := normalize (TreeScan.Travel.Inputs.Test.code c.template)
def prior (i m : Term n) := Prefix.below c.test i m

theorem plain : QuantifierFree c.template :=
  .imp (.eq _ _) (.imp (.imp (.eq _ _) .falsum) (.eq _ _))

theorem instanceEq (i m : Term n) :
    c.template.subst (slots i m) = c.onIndex i m := by
  simp only [template,onIndex,Descent.source,depth,claim,room,fst,output,Bounds.valid,Bounds.fitsWidth,
    nonzeroTerm,Formula.neg,scopeValue,Formula.subst,Term.subst_ternary,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst,slots,Fin.cases_zero]
  rfl

def encode (h : Proof Δ (c.onIndex i m)) : Proof Δ (Prefix.holds c.test i m) := by
  rw [← c.instanceEq] at h
  exact give ((correct (slots i m) c.plain).give h)
def decode (h : Proof Δ (Prefix.holds c.test i m)) : Proof Δ (c.onIndex i m) := by
  rw [← c.instanceEq]
  exact (correct (slots i m) c.plain).take (take h)

def transfer (ex : Proof Δ (.eq x y)) (ed : Proof Δ (.eq d v))
    (h : Proof Δ (c.claim m d x)) : Proof Δ (c.claim m v y) := by
  have e := mapTwo .add (.refl (fst m)) ed
  refine .impIntro ?_
  have u : Proof (Bounds.valid c.ar (room m v) y :: Δ)
      (Bounds.valid c.ar (room m v) y) := .logical (.premise .zero)
  have r := Bounds.transport (mapOne c.ar (PRA.under _ ex.symmEq)) u
  have z := (PRA.under _ h).impElim (TreeScan.scopedBy (needLive r)
    (TreeScan.replaceBound (mapOne .succ (PRA.under _ e.symmEq)) (.refl _) (TreeScan.slotBound r)))
  exact (PRA.under _ (Internal.mapThree c.check (.refl m) ed.symmEq ex.symmEq)).eqTrans z

def atKey (h : Proof Δ (Prefix.holds c.test (WidthScan.key x d) m)) :
    Proof Δ (c.claim m d x) := by
  have l := pairFields.left (Γ := Δ) x (WidthScan.reserve x d)
  have r := WidthScan.extract (Δ := Δ) x d
  have e := (mapTwo Indexed.address l r).eqTrans (addressEq x d)
  exact c.transfer l r ((c.decode h).impElim e)

def usePrior (h : Proof Δ (c.prior i m))
    (lt : Proof Δ (lower i (.unary .succ (WidthScan.key x d)))) :
    Proof Δ (c.claim m d x) :=
  c.atKey (Prefix.get _ h lt)

def Local := ∀ {j : Nat} {Γ : List (Formula j)} {m d x : Term j},
    Proof Γ (c.prior (WidthScan.key x d) m) → Proof Γ (c.claim m d x)

def step (r : c.Local) : Prefix.Step c.test := by
  intro j Γ i m h
  refine c.encode (.impIntro ?_)
  let E := Formula.eq (.binary Indexed.address (source i) (depth i)) i
  have e : Proof (E :: Γ) E := .logical (.premise .zero)
  have v := e.symmEq.eqTrans (addressEq (source i) (depth i))
  exact r (liveEq (mapTwo (Prefix.before c.test) v (.refl m)) (PRA.under E h))

def prove (r : c.Local) (m d x : Term n) : Proof Δ (c.claim m d x) :=
  c.atKey (Prefix.run c.test (c.step r) _ _)

def Case (m d x : Term n) := ∀ {Γ : List (Formula n)},
  Proof Γ (c.prior (WidthScan.key x d) m) → Proof Γ (Bounds.valid c.ar (room m d) x) →
    Proof Γ (c.output m d x)

def changeCase (e : Proof Δ (.eq x y))
    (h : Proof Δ (c.prior (WidthScan.key x d) m))
    (ok : Proof Δ (Bounds.valid c.ar (room m d) x))
    (r : c.Case m d y) : Proof Δ (c.output m d x) :=
  (Internal.mapThree c.check (.refl _) (.refl _) e).eqTrans
    (r (liveEq (mapTwo (Prefix.before c.test) (keyEq d e) (.refl m)) h)
      (Bounds.transport (mapOne c.ar e) ok))

def dispatch (j : Nat) (tag x : Term n)
    (yes : c.Case m d (cons (.numeral j) x))
    (no : c.Case m d (cons (Nat.repeat (Term.unary .succ) (j+1) (.unary .pred tag)) x)) :
    c.Case m d (cons (Nat.repeat (Term.unary .succ) j tag) x) := by
  intro Γ h ok
  refine casesOf (zeroCases tag) ?_ ?_
  · have e : Proof (.eq tag .zero :: Γ) (.eq tag .zero) := .logical (.premise .zero)
    have v := bump j e
    rw [bumpZero] at v
    exact c.changeCase (mapTwo .nodeCode v (.refl x)) (PRA.under _ h) (PRA.under _ ok) yes
  · let E := Formula.eq tag (.unary .succ (.unary .pred tag))
    have e : Proof (E :: Γ) E := .logical (.premise .zero)
    have v := bump j e
    rw [bumpNext] at v
    exact c.changeCase (mapTwo .nodeCode v (.refl x)) (PRA.under _ h) (PRA.under _ ok) no

def impossible (bad : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (.unary c.ar x) .zero)) :
    c.Case m d x := fun _ ok => .absurd (.impElim (needLive ok) bad)

def unpack (j : Nat) (x : Term n) (r : ∀ a b : Term n, c.Case m d (Translation.split (.numeral j) a b)) :
    c.Case m d (cons (.numeral j) x) := by
  intro Γ h ok
  exact c.changeCase (mapTwo .nodeCode (.refl _) (PairRange.allPairs x).symmEq) h ok (r _ _)

def assemble (zero : ∀ {j : Nat} {Γ : List (Formula j)}, Proof Γ (.eq (.unary c.ar .zero) .zero))
    (r : ∀ {j : Nat} (m d tag x : Term j), c.Case m d (cons tag x)) : c.Local := by
  intro j Γ m d x h
  let E := Bounds.valid c.ar (room m d) x
  have ok : Proof (E :: Γ) E := .logical (.premise .zero)
  have nz : Proof (E :: Γ) (nonzeroTerm x) :=
    .impIntro (.impElim (PRA.under _ (needLive ok))
      ((mapOne c.ar (.logical (.premise .zero))).eqTrans zero))
  exact .impIntro (c.changeCase (PairRange.nonempty nz).symmEq (PRA.under _ h) ok (r _ _ _ _))

end Spec
end TimeTravelZF.Arithmetic.Certificate.SeedDescent
