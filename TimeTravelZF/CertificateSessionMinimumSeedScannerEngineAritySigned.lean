import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineArity
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Translation (split leftAt rightAt fromLeft fromRight fromTail fromDeeper)
open Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue extendBound slotBound scopedBy replaceBound)
open ArityProgram (termArity atomArity formulaArity)
open Bounds (inForm inTerm fitsWidth)
open Inaccessible.Induction
open TreeScan.Travel (pair fst snd)
variable {n : Nat} {Δ : List (Formula n)} {m w d v x y a b p q z : Term n}
set_option maxRecDepth 8000
set_option maxHeartbeats 300000
set_option pp.maxSteps 100

open SeedDescent (room)
open TreeScan.Travel.Inputs (Test.code Test.correct)

def signed (x : Term n) := Term.binary AuxCode.signed x .zero
def eqAtom (x y : Term n) :
    Proof Δ (.eq (signed (cons .zero (split .zero x y))) (split (.numeral 6) x y)) := by
  let s := AuxCode.step
  let z := cons .zero (split .zero x y)
  have h := MP.right (sourceAt (Δ := Δ) s z .zero)
  refine (unfoldAt s z .zero).eqTrans (branchHit _ 0 ?_)
  exact takeZero _ _ _ _ (MP.left h) (wrapAt 6 (MP.right h))

def ltAtom (x y : Term n) :
    Proof Δ (.eq (signed (cons .zero (split .one x y))) (split (.numeral 7) x y)) := by
  let s := AuxCode.step
  let z := cons .zero (split .one x y)
  have h := MP.right (sourceAt (Δ := Δ) s z .zero)
  refine (unfoldAt s z .zero).eqTrans (branchHit _ 0 ?_)
  exact takeSucc _ _ _ _ (i := .zero) (MP.left h) (wrapAt 7 (MP.right h))

def negative (x : Term n) :
    Proof Δ (.eq (signed (cons .one x)) (cons (.numeral 8) (signed x))) := by
  let s := AuxCode.step
  refine (unfoldAt s _ .zero).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _ (branchHit _ 1 ?_))
  exact wrapAt 8 (fromTail s .one x .zero)

def both (x y : Term n) :
    Proof Δ (.eq (signed (split (.numeral 2) x y)) (split (.numeral 9) (signed x) (signed y))) := by
  let s := AuxCode.step
  let i := Term.numeral (n := n) 2
  refine (unfoldAt s _ .zero).eqTrans (branchSkip (i := 0) (j := 2) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchHit _ 2 ?_)))
  exact wrapAt 9 (binaryComp .pairCode _ _ _ (fromLeft s i x y .zero) (fromRight s i x y .zero))

def binder (x : Term n) :
    Proof Δ (.eq (signed (cons (.numeral 3) x)) (cons (.numeral 11) (signed x))) := by
  let s := AuxCode.step
  refine (unfoldAt s _ .zero).eqTrans (branchSkip (i := 0) (j := 3) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchSkip (i := 2) (by decide) _ ?_)))
  exact wrapAt 11 (fromTail s (.numeral 3) x .zero)

def checkAt (atom : Bool) (m d x : Term n) :=
  valid (room m d) (signed (if atom then cons .zero x else x))
def schema (atom : Bool) := checkAt atom (.var (n := 3) 0) (.var 1) (.var 2)
def check (atom : Bool) := TreeScan.Travel.Inputs.Test.code (schema atom)
def tests : SeedDescent.Tests := ⟨SeedDenotation.tests.term,check true,check false⟩

theorem sub (atom : Bool) (m d x : Term n) :
    (schema atom).subst (Scan.inputs m d x) = checkAt atom m d x := by
  cases atom <;> simp only [schema,checkAt,valid,Bounds.valid,fitsWidth,scopeValue,nonzeroTerm,
    room,fst,Bool.false_eq_true,ite_false,ite_true,signed,cons,Formula.neg,Formula.subst,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one] <;> rfl

def give (atom : Bool) (h : Proof Δ (checkAt atom m d x)) :
    Proof Δ (.eq (.ternary (check atom) m d x) .one) := by
  rw [← sub] at h
  exact (TreeScan.Travel.Inputs.Test.correct (Scan.inputs m d x)
    (A := schema atom) (.imp (.eq _ _) .falsum)).give h

def take {atom : Bool} (h : Proof Δ (.eq (.ternary (check atom) m d x) .one)) :
    Proof Δ (checkAt atom m d x) := by
  rw [← sub]
  exact (TreeScan.Travel.Inputs.Test.correct (Scan.inputs m d x)
    (A := schema atom) (.imp (.eq _ _) .falsum)).take h

def joinOk (l : Proof Δ (fitsWidth w x)) (r : Proof Δ (fitsWidth w y)) :
    Proof Δ (fitsWidth w (joinValue x y)) := by
  have h := needLive l
  have k := needLive r
  have e := (Script.Scan.passLive (y := .ternary .ifZero y .zero (TreeScan.larger x y)) h).eqTrans
    (Script.Scan.passLive k)
  have live := TreeScan.positiveOf (extendBound (Proof.conjLeft (TreeScan.maxBounds _ y)) (TreeScan.atLeastOne h))
  have le := TreeScan.capMax (slotBound l) (slotBound r)
  exact Bounds.transport e.symmEq (scopedBy live le)

def laws : tests.Laws where
  variableAt h := SeedDenotation.laws.variableAt h
  literal h := SeedDenotation.laws.literal h
  successor h v := SeedDenotation.laws.successor h v
  plus h l p q := SeedDenotation.laws.plus h l p q
  times h l p q := SeedDenotation.laws.times h l p q
  same := by
    intro n Γ m d x y h l _ _
    apply give true
    exact move (eqAtom x y) (Bounds.transport (pair6 x y).symmEq (joinOk h l))
  less := by
    intro n Γ m d x y h l _ _
    apply give true
    exact move (ltAtom x y) (Bounds.transport (pair7 x y).symmEq (joinOk h l))
  atomic _ h := give false (take (atom := true) h)
  negative := by
    intro n Γ m d x _ h
    apply give false
    exact move (negative x) (Bounds.transport (neg _).symmEq (take (atom := false) h))
  both := by
    intro n Γ m d x y _ _ h l
    apply give false
    exact move (both x y) (joinValid (take (atom := false) h) (take (atom := false) l))
  binder := by
    intro n Γ m d x _ h
    apply give false
    exact move (binder x) (bind (widen (addSucc _ _) (take (atom := false) h)))

def signedValid (ok : Proof Δ (Uniform.admissible m x)) : Proof Δ (valid m (signed x)) := by
  let h := laws.accepted .zero ok
  exact widen ((mapTwo .add (pairFields.left m .zero) (.refl .zero)).eqTrans (addZero m)) (take (atom := false) h)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity
