import TimeTravelZF.CounterDiagonal
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Evaluation
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger.Seal.Back.Uniform
variable {g b q w : Term n} {xs : List (Term n)} {P Q : Formula n}


/-- A test is required to recognize truth by the value one. Other
values need not be canonical. -/
structure Decision (P : Formula n) where
  test : Program n
  correct : Test.Reflects Term.var test P

namespace Decision

def equality (x y : Term n) : Decision (Formula.eq x y) where
  test := equalP (Test.term x) (Test.term y)
  correct := by
    have h := Test.equality Term.var x y
    rw [Selection.identitySubst,Selection.identitySubst] at h
    exact h

def neg (p : Decision P) : Decision P.neg :=
  ⟨_,Test.implies p.correct (Test.bottom Term.var)⟩

def conj (p : Decision P) (q : Decision Q) : Decision (.conj P Q) :=
  ⟨_,Test.both p.correct q.correct⟩

def choose (p : Decision P) (a b : Term n) :=
  Term.app (ifOne p.test (Test.term a) (Test.term b)) Term.var

def yes (p : Decision P) (h : Proof Δ P) (a b : Term n) :
    Proof Δ (.eq (p.choose a b) a) :=
  Orient.selectYes (p.correct.give h) (Selection.compile a)

def no (p : Decision P) (h : Proof Δ P.neg) (a b : Term n) :
    Proof Δ (.eq (p.choose a b) b) := by
  have e : Proof Δ (Formula.eq (.app p.test Term.var) .one).neg :=
    .impIntro (.impElim (PRA.under _ h) (p.correct.take assumeEq))
  exact Orient.selectNo e (Selection.compile b)

end Decision

structure Environment (Δ : List (Formula n)) (xs : List (Term n)) (d g : Term n) (need : Bool := false) where
  scope : Proof Δ (inScope d g)
  values : Numerals.Values Δ g xs
  cover : Clauses.Covers Δ d (xs.length+1) Term.numeral
  omegaWhen : need = true → Proof Δ (present g (Numerals.omegaAt xs.length)) := by
    intro e; contradiction

variable {need : Bool}

namespace Environment

def under (h : Environment Δ xs d g need) (A : Formula n) : Environment (A :: Δ) xs d g need where
  scope := PRA.under _ h.scope
  values j i e := PRA.under _ (h.values j i e)
  cover j e := PRA.under _ (h.cover j e)
  omegaWhen e := PRA.under _ (h.omegaWhen e)

def add (h : Environment Δ xs d g need) (e : Proof Δ (fitsAt d x)) :
    Environment Δ xs d (TreeScan.push x g) need where
  scope := scopeCons e h.scope
  values := Numerals.addHead _ h.values
  cover := h.cover
  omegaWhen e := presentTail _ (h.omegaWhen e)

end Environment

/-- A positive arithmetic result closes a denied set formula. A
negative result closes the set formula itself. Each script has its
own exact length so that it can be used as the first branch of a cut. -/
structure Checks (xs : List (Term n)) (P : Formula n) (x : Term n) (need : Bool := false) where
  decision : Decision P
  yesCode : Term n
  yesCost : Term n
  noCode : Term n
  noCost : Term n
  positive : ∀ {Δ : List (Formula n)} {d g : Term n}, (b : Term n) → Environment Δ xs d g need →
    Proof Δ P → Proof Δ (present g (negCode x)) → Proof Δ (segment yesCode d g b yesCost)
  negative : ∀ {Δ : List (Formula n)} {d g : Term n}, (b : Term n) → Environment Δ xs d g need →
    Proof Δ P.neg → Proof Δ (present g x) → Proof Δ (segment noCode d g b noCost)

namespace Checks

def neg (a : Checks xs P x need) : Checks xs P.neg (negCode x) need where
  decision := a.decision.neg
  yesCode := forceCode x a.noCode
  yesCost := .unary .succ a.noCost
  noCode := a.yesCode
  noCost := a.yesCost
  positive b env h mem := by
    have fit := liveEq (negScope _ _) (Counter.strip env.scope mem)
    exact double env.scope mem (a.negative b (env.add fit) h (presentHead _ _))
  negative b env h mem :=
    a.positive b env (.impElim (.peirce (B := .falsum))
      (.impIntro (.absurd (.impElim (PRA.under _ h) (.logical (.premise .zero)))))) mem

def conjYes (a : Checks xs P x need) (c : Checks xs Q y need)
    (b : Term n) (env : Environment Δ xs d g need) (ok : Proof Δ (.conj P Q))
    (mem : Proof Δ (present g (negCode (sourceJoin x y)))) :
    Proof Δ (segment (splitCode x y a.yesCode c.yesCode) d g b
      (.unary .succ (.binary .add a.yesCost c.yesCost))) := by
  have parts := joinScope (Counter.strip env.scope mem)
  exact splitNeg env.scope mem
    (a.positive _ (env.add (negateFit (.conjLeft parts))) (.conjLeft ok) (presentHead _ _))
    (c.positive b (env.add (negateFit (.conjRight parts))) (.conjRight ok) (presentHead _ _))

def conjNo (a : Checks xs P x need) (c : Checks xs Q y need)
    (b : Term n) (env : Environment Δ xs d g need) (bad : Proof Δ (Formula.conj P Q).neg)
    (mem : Proof Δ (present g (sourceJoin x y))) :
    Proof Δ (segment (Numerals.unpackCode x y (a.decision.choose c.noCode a.noCode)) d g b
      (.unary .succ (a.decision.choose c.noCost a.noCost))) := by
  have parts := joinScope (memberScope env.scope mem)
  have more := (env.add (Proof.conjRight parts)).add (Proof.conjLeft parts)
  refine unpack env.scope mem (Orient.split P ?_ ?_)
  · have h : Proof (P :: Δ) P := .logical (.premise .zero)
    have no : Proof (P :: Δ) Q.neg := .impIntro (.impElim (PRA.under _ (PRA.under _ bad))
      (.conjIntro (PRA.under _ h) (.logical (.premise .zero))))
    have run := c.negative b (more.under P) no (presentTail _ (presentHead _ _))
    exact Numerals.moveScript (a.decision.yes h _ _).symmEq
      (moveLength (a.decision.yes h _ _).symmEq run)
  · have h : Proof (P.neg :: Δ) P.neg := .logical (.premise .zero)
    have run := a.negative b (more.under P.neg) h (presentHead _ _)
    exact Numerals.moveScript (a.decision.no h _ _).symmEq
      (moveLength (a.decision.no h _ _).symmEq run)

def conj (a : Checks xs P x need) (c : Checks xs Q y need) : Checks xs (.conj P Q) (sourceJoin x y) need where
  decision := a.decision.conj c.decision
  yesCode := splitCode x y a.yesCode c.yesCode
  yesCost := .unary .succ (.binary .add a.yesCost c.yesCost)
  noCode := Numerals.unpackCode x y (a.decision.choose c.noCode a.noCode)
  noCost := .unary .succ (a.decision.choose c.noCost a.noCost)
  positive := conjYes a c
  negative := conjNo a c

end Checks

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
