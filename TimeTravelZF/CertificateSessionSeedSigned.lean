import TimeTravelZF.CertificateSessionSeedDescent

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

structure Tests where
  term : Program 3
  atom : Program 3
  form : Program 3

namespace Tests

def terms (c : Tests) : Spec := ⟨termArity,c.term⟩
def atoms (c : Tests) : Spec := ⟨atomArity,c.atom⟩
def forms (c : Tests) : Spec := ⟨formulaArity,c.form⟩

structure Laws (c : Tests) where
  variableAt : ∀ {j : Nat} {Γ : List (Formula j)} {m d x : Term j},
    Proof Γ (lower (room m d) (.unary .succ x)) → Proof Γ (c.terms.output m d (cons .zero x))
  literal : ∀ {j : Nat} {Γ : List (Formula j)} {m d x : Term j},
    Proof Γ (Formula.eq x .zero) → Proof Γ (c.terms.output m d (cons .one x))
  successor : ∀ {j : Nat} {Γ : List (Formula j)} {m d x : Term j},
    Proof Γ (inTerm (room m d) x) → Proof Γ (c.terms.output m d x) → Proof Γ (c.terms.output m d (cons (.numeral 2) x))
  plus : ∀ {j : Nat} {Γ : List (Formula j)} {m d x y : Term j},
    Proof Γ (inTerm (room m d) x) → Proof Γ (inTerm (room m d) y) →
    Proof Γ (c.terms.output m d x) → Proof Γ (c.terms.output m d y) →
    Proof Γ (c.terms.output m d (Translation.split (.numeral 3) x y))
  times : ∀ {j : Nat} {Γ : List (Formula j)} {m d x y : Term j},
    Proof Γ (inTerm (room m d) x) → Proof Γ (inTerm (room m d) y) →
    Proof Γ (c.terms.output m d x) → Proof Γ (c.terms.output m d y) →
    Proof Γ (c.terms.output m d (Translation.split (.numeral 4) x y))
  same : ∀ {j : Nat} {Γ : List (Formula j)} {m d x y : Term j},
    Proof Γ (inTerm (room m d) x) → Proof Γ (inTerm (room m d) y) →
    Proof Γ (c.terms.output m d x) → Proof Γ (c.terms.output m d y) →
    Proof Γ (c.atoms.output m d (Translation.split (.numeral 0) x y))
  less : ∀ {j : Nat} {Γ : List (Formula j)} {m d x y : Term j},
    Proof Γ (inTerm (room m d) x) → Proof Γ (inTerm (room m d) y) →
    Proof Γ (c.terms.output m d x) → Proof Γ (c.terms.output m d y) →
    Proof Γ (c.atoms.output m d (Translation.split (.numeral 1) x y))
  atomic : ∀ {j : Nat} {Γ : List (Formula j)} {m d x : Term j},
    Proof Γ (inAtom (room m d) x) → Proof Γ (c.atoms.output m d x) → Proof Γ (c.forms.output m d (cons .zero x))
  negative : ∀ {j : Nat} {Γ : List (Formula j)} {m d x : Term j},
    Proof Γ (inForm (room m d) x) → Proof Γ (c.forms.output m d x) → Proof Γ (c.forms.output m d (cons .one x))
  both : ∀ {j : Nat} {Γ : List (Formula j)} {m d x y : Term j},
    Proof Γ (inForm (room m d) x) → Proof Γ (inForm (room m d) y) →
    Proof Γ (c.forms.output m d x) → Proof Γ (c.forms.output m d y) →
    Proof Γ (c.forms.output m d (Translation.split (.numeral 2) x y))
  binder : ∀ {j : Nat} {Γ : List (Formula j)} {m d x : Term j},
    Proof Γ (inForm (room m (.unary .succ d)) x) → Proof Γ (c.forms.output m (.unary .succ d) x) → Proof Γ (c.forms.output m d (cons (.numeral 3) x))

namespace Laws
variable {c : Tests} (L : c.Laws)
include L
def variableRule (m d x : Term n) : c.terms.Case m d (cons .zero x) :=
  fun _ ok => L.variableAt (Bounds.variableBound ok)

def literalRule (m d x : Term n) : c.terms.Case m d (cons .one x) := by
  intro Γ _ ok
  exact L.literal (Bounds.literalBound ok)

def successorRule (m d x : Term n) : c.terms.Case m d (cons (.numeral 2) x) := by
  intro Γ h ok
  have ih := c.terms.usePrior h (WidthScan.less d (rightBound _ _))
  have child := Bounds.transport (Bounds.nextEq x) ok
  exact L.successor child (ih.impElim child)

omit L in
def binaryRule (c : Spec) (j : Nat) (m d x y : Term n)
    (e : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (.unary c.ar (Translation.split (.numeral j) x y))
      (joinValue (.unary c.ar x) (.unary c.ar y))))
    (r : ∀ {Γ : List (Formula n)}, Proof Γ (Bounds.valid c.ar (room m d) x) →
      Proof Γ (Bounds.valid c.ar (room m d) y) → Proof Γ (c.output m d x) →
      Proof Γ (c.output m d y) →
      Proof Γ (c.output m d (Translation.split (.numeral j) x y))) :
    c.Case m d (Translation.split (.numeral j) x y) := by
  intro Γ h ok
  have both := Bounds.splitAt e ok
  have l := c.usePrior h (WidthScan.less d (lhsLt _ _ _))
  have u := c.usePrior h (WidthScan.less d (rhsLt _ _ _))
  exact r both.conjLeft both.conjRight (l.impElim both.conjLeft) (u.impElim both.conjRight)

def termNode (m d tag x : Term n) : c.terms.Case m d (cons tag x) := by
  refine c.terms.dispatch 0 tag x (L.variableRule m d x) ?_
  refine c.terms.dispatch 1 _ x (L.literalRule m d x) ?_
  refine c.terms.dispatch 2 _ x (L.successorRule m d x) ?_
  refine c.terms.dispatch 3 _ x (c.terms.unpack 3 x (fun a b =>
    binaryRule c.terms 3 m d a b (Bounds.plusEq a b) L.plus)) ?_
  refine c.terms.dispatch 4 _ x (c.terms.unpack 4 x (fun a b =>
    binaryRule c.terms 4 m d a b (Bounds.timesEq a b) L.times)) ?_
  exact c.terms.impossible (Bounds.overflow Bounds.termRows _ x)

def termLocal : c.terms.Local :=
  c.terms.assemble (Bounds.nullEq Bounds.termRows) L.termNode

def termProof (m d : Term n) (ok : Proof Δ (inTerm (room m d) x)) :
    Proof Δ (c.terms.output m d x) :=
  (c.terms.prove L.termLocal m d x).impElim ok

def atomNode (m d tag x : Term n) : c.atoms.Case m d (cons tag x) := by
  refine c.atoms.dispatch 0 tag x (c.atoms.unpack 0 x ?_) ?_
  · intro a b Γ _ ok
    have both := Bounds.splitAt (Bounds.sameArity a b) ok
    exact L.same both.conjLeft both.conjRight (L.termProof m d both.conjLeft) (L.termProof m d both.conjRight)
  refine c.atoms.dispatch 1 _ x (c.atoms.unpack 1 x ?_) ?_
  · intro a b Γ _ ok
    have both := Bounds.splitAt (Bounds.lessArity a b) ok
    exact L.less both.conjLeft both.conjRight (L.termProof m d both.conjLeft) (L.termProof m d both.conjRight)
  exact c.atoms.impossible (Bounds.overflow Bounds.atomRows _ x)

def atomLocal : c.atoms.Local :=
  c.atoms.assemble (Bounds.nullEq Bounds.atomRows) L.atomNode

def atomProof (m d : Term n) (ok : Proof Δ (inAtom (room m d) x)) :
    Proof Δ (c.atoms.output m d x) :=
  (c.atoms.prove L.atomLocal m d x).impElim ok

def atomRule (m d x : Term n) : c.forms.Case m d (cons .zero x) :=
  fun _ ok => L.atomic (Bounds.transport (Bounds.atomicArity x) ok) (L.atomProof m d (Bounds.transport (Bounds.atomicArity x) ok))

def negRule (m d x : Term n) : c.forms.Case m d (cons .one x) := by
  intro Γ h ok
  have ih := c.forms.usePrior h (WidthScan.less d (rightBound _ _))
  exact L.negative (Bounds.transport (Bounds.negativeArity x) ok) (ih.impElim (Bounds.transport (Bounds.negativeArity x) ok))

omit L in
def widen (e : Proof Δ (.eq w v)) (ok : Proof Δ (inForm w x)) :
    Proof Δ (inForm v x) :=
  TreeScan.scopedBy (needLive ok)
    (TreeScan.replaceBound (mapOne .succ e) (.refl _) (TreeScan.slotBound ok))

def binderRule (m d x : Term n) : c.forms.Case m d (cons (.numeral 3) x) := by
  intro Γ h ok
  have ih := c.forms.usePrior h (WidthScan.deeper d (rightBound _ _))
  have inner := ih.impElim (widen (addSucc (fst m) d).symmEq (Bounds.childBound ok))
  exact L.binder (widen (addSucc (fst m) d).symmEq (Bounds.childBound ok)) inner

def formNode (m d tag x : Term n) : c.forms.Case m d (cons tag x) := by
  refine c.forms.dispatch 0 tag x (L.atomRule m d x) ?_
  refine c.forms.dispatch 1 _ x (L.negRule m d x) ?_
  refine c.forms.dispatch 2 _ x (c.forms.unpack 2 x (fun a b =>
    binaryRule c.forms 2 m d a b (Bounds.andArity a b) L.both)) ?_
  refine c.forms.dispatch 3 _ x (L.binderRule m d x) ?_
  exact c.forms.impossible (Bounds.overflow Bounds.formRows _ x)

def formLocal : c.forms.Local :=
  c.forms.assemble (Bounds.nullEq Bounds.formRows) L.formNode


def accepted (extra : Term n) (ok : Proof Δ (Uniform.admissible m x)) :
    Proof Δ (.eq (.ternary c.form (pair m extra) .zero x) .one) := by
  have eq := (addZero (Δ := Δ) (fst (pair m extra))).eqTrans (pairFields.left m extra)
  exact (c.forms.prove L.formLocal (pair m extra) .zero x).impElim
    (widen eq.symmEq (Bounds.initial ok))

end Laws
end Tests
end TimeTravelZF.Arithmetic.Certificate.SeedDescent
