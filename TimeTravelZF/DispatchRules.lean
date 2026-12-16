import TimeTravelZF.TagDispatch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script.Scan

def executableBranches (j : Nat) : Program 2 :=
  (Source.table ZF.Bisimulation.templates Source.reflexivity Source.substitution
    (Source.axiomsP Source.Family.separationProof Source.replacementProof)).getD j (.zero 2)

theorem executableCode : Source.sourceBuilder = dispatch executableBranches 11 tagProgram := rfl

def canonicalFrame (f : Term n) (j : Nat) :=
  atFrame (.numeral j) (tl (.unary .leftCode f)) (.unary .leftCode (.unary .rightCode f))
    (.unary .rightCode (.unary .rightCode f))

def frameNumber {f t : Term n} {j : Nat} (live : Proof Δ (nonzeroTerm (.unary .leftCode f)))
    (tag : Proof Δ (.eq (.binary tagProgram f t) (.numeral j))) :
    Proof Δ (.eq f (canonicalFrame f j)) := by
  have e := (tagOpen f t).symmEq.eqTrans tag
  have script := (PairRange.nonempty live).symmEq.eqTrans (mapTwo .nodeCode e (.refl _))
  exact (PairRange.allPairs f).symmEq.eqTrans
    (mapTwo .pairCode script (PairRange.allPairs _).symmEq)

def outputOK (test : Program 3) (f t a b : Term n) :=
  checked (guarded test) (.binary .nodeCode f t) a b

def inputOK (test : Program 3) (s a b : Term n) :=
  Formula.eq (.ternary (check (guarded test)) s a b) .one

def outputTransport {test : Program 3} {f x t a b v w : Term n}
    (ef : Proof Δ (.eq f x)) (ea : Proof Δ (.eq a v)) (eb : Proof Δ (.eq b w))
    (h : Proof Δ (outputOK test x t v w)) : Proof Δ (outputOK test f t a b) :=
  (mapThree (check (guarded test)) (mapOne .succ (mapTwo .nodeCode ef (.refl t))) ea eb).eqTrans h

/-- The local proof for one tag may rely on the corresponding checker
branch only. Its two outputs use the same tag with independent stacks. -/
structure BranchRule (j : Nat) (g w : Program 2) (test : Program 3) where
  apply : ∀ {m : Nat} {Γ : List (Formula m)} (p d l t a b : Term m),
    let x := atFrame (.numeral j) p d l
    let s := Term.binary (checkerBranches j) x t
    Proof Γ (nonzeroTerm s) → Proof Γ (inputOK test s a b) →
    Proof Γ (outputOK test x t (.binary g x a) (.binary w x b))

variable {g w : Branches} {test : Program 3}

def useBranch {j : Nat} (lt : j < 11) (r : BranchRule j (g j) (w j) test)
    (f t a b : Term n) (ef : Proof Δ (.eq f (canonicalFrame f j)))
    (ok : Proof Δ (nonzeroTerm (.binary rules f t)))
    (prev : Proof Δ (inputOK test (.binary rules f t) a b)) :
    Proof Δ (outputOK test f t (.binary (dispatch g 11 tagProgram) f a)
      (.binary (dispatch w 11 tagProgram) f b)) := by
  let p := tl (.unary .leftCode f)
  let d := Term.unary .leftCode (.unary .rightCode f)
  let l := Term.unary .rightCode (.unary .rightCode f)
  have e := (mapTwo rules ef (.refl t)).eqTrans (ruleAt lt p d l t)
  have child := (mapThree (check (guarded test)) e.symmEq (.refl a) (.refl b)).eqTrans prev
  have parent := r.apply p d l t a b (liveEq e ok) child
  exact outputTransport ef
    ((mapTwo _ ef (.refl a)).eqTrans (dispatchAt g lt p d l a))
    ((mapTwo _ ef (.refl b)).eqTrans (dispatchAt w lt p d l b)) parent

def fromBranches (r : ∀ j, j < 11 → BranchRule j (g j) (w j) test) :
    Local (dispatch g 11 tagProgram) (dispatch w 11 tagProgram) test where
  step := by
    intro m Γ f t a b ok prev
    let xs : Fin 2 → Term m := Fin.cases f (Fin.cases t Fin.elim0)
    have nz := liveEq (checkerOpen f t) ok
    have live := needLive nz
    have accepted := liveEq (passLive live) nz
    refine byTag 11 checkerBranches tagProgram xs accepted ?_
    intro j lt
    refine .impIntro ?_
    have ef := frameNumber (f := f) (t := t) (j := j)
      (PRA.under (Formula.eq (.binary tagProgram f t) (.numeral j)) live) assumeEq
    exact useBranch (g := g) (w := w) lt (r j lt) f t a b ef
      (PRA.under _ ok) (PRA.under _ prev)

def sourceLocal (r : ∀ j, j < 11 → BranchRule j (executableBranches j) (w j) test) :
    Local Source.sourceBuilder (dispatch w 11 tagProgram) test := by
  rw [executableCode]
  exact fromBranches r

end Script.Scan

end TimeTravelZF.Aux.Replay.Numeric.Internal
