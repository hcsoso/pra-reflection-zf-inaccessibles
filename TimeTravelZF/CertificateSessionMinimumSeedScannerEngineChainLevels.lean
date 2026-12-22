import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainNumberRead

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity.TwoLevels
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
variable {i m o o₂ d : Term n}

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

def key (x o d : Term n) := WidthScan.key (WidthScan.key x o) d
def output (m d o x : Term n) :=
  Formula.eq (.ternary c.check m d (WidthScan.key x o)) .one
def claim (m d o x : Term n) :=
  Formula.imp (Bounds.valid c.ar (room m d) x) (c.output m d o x)
def onIndex (i m : Term n) :=
  let a := Descent.source i
  Formula.imp (.eq (key (Descent.source a) (Descent.depth a) (Descent.depth i)) i)
    (c.claim m (Descent.depth i) (Descent.depth a) (Descent.source a))
def template := c.onIndex (.var (n := 2) 0) (.var 1)
def test := normalize (TreeScan.Travel.Inputs.Test.code c.template)
def prior (i m : Term n) := Prefix.below c.test i m

theorem plain : QuantifierFree c.template :=
  .imp (.eq _ _) (.imp (.imp (.eq _ _) .falsum) (.eq _ _))

theorem instanceEq (i m : Term n) :
    c.template.subst (slots i m) = c.onIndex i m := by
  simp only [template,onIndex,key,WidthScan.key,WidthScan.reserve,TreeScan.Travel.plus,TreeScan.Travel.pair,Descent.source,depth,claim,room,fst,output,Bounds.valid,Bounds.fitsWidth,
    nonzeroTerm,Formula.neg,scopeValue,Formula.subst,Term.subst_ternary,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst,slots,Fin.cases_zero]
  rfl

def encode (h : Proof Δ (c.onIndex i m)) : Proof Δ (Prefix.holds c.test i m) := by
  rw [← c.instanceEq] at h
  exact Descent.give ((correct (slots i m) c.plain).give h)
def decode (h : Proof Δ (Prefix.holds c.test i m)) : Proof Δ (c.onIndex i m) := by
  rw [← c.instanceEq]
  exact (correct (slots i m) c.plain).take (Descent.take h)

def shift (ex : Proof Δ (.eq x y)) (eo : Proof Δ (.eq o o₂)) :
    Proof Δ (.eq (WidthScan.key x o) (WidthScan.key y o₂)) :=
  mapTwo .pairCode ex (mapTwo .add ex (mapTwo .add ex eo))

def transfer (eo : Proof Δ (.eq o o₂)) (ex : Proof Δ (.eq x y)) (ed : Proof Δ (.eq d v))
    (h : Proof Δ (c.claim m d o x)) : Proof Δ (c.claim m v o₂ y) := by
  have e := mapTwo .add (.refl (fst m)) ed
  refine .impIntro ?_
  have u : Proof (Bounds.valid c.ar (room m v) y :: Δ)
      (Bounds.valid c.ar (room m v) y) := .logical (.premise .zero)
  have r := Bounds.transport (mapOne c.ar (PRA.under _ ex.symmEq)) u
  have z := (PRA.under _ h).impElim (TreeScan.scopedBy (needLive r)
    (TreeScan.replaceBound (mapOne .succ (PRA.under _ e.symmEq)) (.refl _) (TreeScan.slotBound r)))
  exact (PRA.under _ (Internal.mapThree c.check (.refl m) ed.symmEq (shift ex.symmEq eo.symmEq))).eqTrans z

def atKey (h : Proof Δ (Prefix.holds c.test (key x o d) m)) :
    Proof Δ (c.claim m d o x) := by
  have l : Proof Δ (.eq (Descent.source (key x o d)) (WidthScan.key x o)) := pairFields.left _ _
  have a := (mapOne .leftCode l).eqTrans (pairFields.left _ _)
  have b := (mapTwo .sub (mapTwo .sub (mapOne .rightCode l) (mapOne .leftCode l))
    (mapOne .leftCode l)).eqTrans (WidthScan.extract x o)
  have v := WidthScan.extract (Δ := Δ) (WidthScan.key x o) d
  exact c.transfer b a v ((c.decode h).impElim (shift (shift a b) v))

def usePrior (h : Proof Δ (c.prior i m))
    (lt : Proof Δ (lower i (.unary .succ (key x o d)))) :
    Proof Δ (c.claim m d o x) :=
  c.atKey (Prefix.get _ h lt)

def Local := ∀ {j : Nat} {Γ : List (Formula j)} {m d o x : Term j},
    Proof Γ (c.prior (key x o d) m) → Proof Γ (c.claim m d o x)

def step (r : c.Local) : Prefix.Step c.test := by
  intro j Γ i m h
  refine c.encode (.impIntro ?_)
  let E := Formula.eq (key (Descent.source (Descent.source i)) (Descent.depth (Descent.source i)) (Descent.depth i)) i
  have e : Proof (E :: Γ) E := .logical (.premise .zero)
  have v := e.symmEq
  exact r (liveEq (mapTwo (Prefix.before c.test) v (.refl m)) (PRA.under E h))

def prove (r : c.Local) (m d o x : Term n) : Proof Δ (c.claim m d o x) :=
  c.atKey (Prefix.run c.test (c.step r) _ _)

def Case (m d o x : Term n) := ∀ {Γ : List (Formula n)},
  Proof Γ (c.prior (key x o d) m) → Proof Γ (Bounds.valid c.ar (room m d) x) →
    Proof Γ (c.output m d o x)

def changeCase (e : Proof Δ (.eq x y))
    (h : Proof Δ (c.prior (key x o d) m))
    (ok : Proof Δ (Bounds.valid c.ar (room m d) x))
    (r : c.Case m d o y) : Proof Δ (c.output m d o x) :=
  (Internal.mapThree c.check (.refl _) (.refl _) (keyEq o e)).eqTrans
    (r (liveEq (mapTwo (Prefix.before c.test) (keyEq d (keyEq o e)) (.refl m)) h)
      (Bounds.transport (mapOne c.ar e) ok))

def dispatch (j : Nat) (tag x : Term n)
    (yes : c.Case m d o (cons (.numeral j) x))
    (no : c.Case m d o (cons (Nat.repeat (Term.unary .succ) (j+1) (.unary .pred tag)) x)) :
    c.Case m d o (cons (Nat.repeat (Term.unary .succ) j tag) x) := by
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
    c.Case m d o x := fun _ ok => .absurd (.impElim (needLive ok) bad)

def unpack (j : Nat) (x : Term n) (r : ∀ a b : Term n, c.Case m d o (Translation.split (.numeral j) a b)) :
    c.Case m d o (cons (.numeral j) x) := by
  intro Γ h ok
  exact c.changeCase (mapTwo .nodeCode (.refl _) (PairRange.allPairs x).symmEq) h ok (r _ _)

def assemble (zero : ∀ {j : Nat} {Γ : List (Formula j)}, Proof Γ (.eq (.unary c.ar .zero) .zero))
    (r : ∀ {j : Nat} (m d o tag x : Term j), c.Case m d o (cons tag x)) : c.Local := by
  intro j Γ m d o x h
  let E := Bounds.valid c.ar (room m d) x
  have ok : Proof (E :: Γ) E := .logical (.premise .zero)
  have nz : Proof (E :: Γ) (nonzeroTerm x) :=
    .impIntro (.impElim (PRA.under _ (needLive ok))
      ((mapOne c.ar (.logical (.premise .zero))).eqTrans zero))
  exact .impIntro (c.changeCase (PairRange.nonempty nz).symmEq (PRA.under _ h) ok (r _ _ _ _ _))

end Spec
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity.TwoLevels

