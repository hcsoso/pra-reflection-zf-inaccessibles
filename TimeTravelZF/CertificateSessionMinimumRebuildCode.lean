import TimeTravelZF.CertificateAddressQuote
import TimeTravelZF.CertificateMenuSub
import TimeTravelZF.CertificateCompileTerm
import TimeTravelZF.TripAgreementProofTreeNumericBuild

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumRebuildCode
open Program Stopping Coding PRLogic
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement TreeScan.Travel.Agreement.ProofTree
open TreeScan.Travel.Inputs TreeScan.Travel.Inputs.Archive.Links
open Indexed (W X fetch atKey env)
open Target (P choose choice previous previousL previousR)
open Library.Encode (val)
open Source.Quote (form)
variable {n m : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option pp.maxSteps 140

def frame : Term 3 := .var 0
def value : Term 3 := .var 1
def evidence : Term 3 := .var 2

def template (A : Aux.F) := NumericLift.rebuild A frame value evidence

theorem plug (A : Aux.F) (v a c : Term n) :
    MenuSub.applyList.eval (two (term (template A)) (listCode term [v,a,c])) =
      term (NumericLift.rebuild A v a c) := by
  have sub {m : Nat} (B : Aux.F) (σ : Fin m → Term n) (w x d : Term m) :
      (NumericLift.rebuild B w x d).subst σ =
        NumericLift.rebuild B (w.subst σ) (x.subst σ) (d.subst σ) := by
    induction B generalizing w x d <;>
      simp only [NumericLift.rebuild,TreeScan.node,Cert.header,Cert.pointer,Cert.details,
        val,Env.extended,Script.Scan.hd,Script.Scan.tl,lhs,rhs,snd,Travel.pair,
        Term.subst_zero,Term.subst_binary,Term.subst_unary, *]
  rw [MenuSub.applyListEq [v,a,c] (template A),template,sub]
  rfl

def descend (p : P) (v a c : Term 3) :=
  MenuSub.applyList.apply₂ p (Target.c (listCode term [v,a,c]))

theorem descendEq {p : P} {ρ : Fin 2 → Nat} {B : Aux.F}
    (h : p.eval ρ = term (template B)) (v a c : Term 3) :
    (descend p v a c).eval ρ = term (NumericLift.rebuild B v a c) := by
  rw [descend,app₂,h,Target.cEq,plug]

def empty := Target.c (term (.zero : Term 3))
def quoted := Target.wrapP 1 (Target.wrapP 2 (Target.pair (AddressCode.quote.apply₁ X)
  (Target.pair empty (Target.pair empty (Target.c 0)))))

theorem quotedEq (s : P) (A : Aux.F) (d : Nat) :
    quoted.eval (env s (formulaCode A) d) = term (val (n := 3) (form A)) := by
  rw [quoted,Target.wrapEq,Target.wrapEq,Target.pairEq,app₁,Indexed.source,
    AddressCode.quoteEq,Target.pairEq,Target.pairEq,empty,Target.cEq,Target.cEq]
  rfl

def glue := Target.binary (program pairCode)

def assemble (l r : P) : P :=
  let tail := Target.c (term (Travel.pair value (Travel.pair frame (Cert.pointer evidence))))
  Target.binary (program nodeCode) (glue quoted tail) (glue l r)

theorem assembleEq (A : Aux.F) {s l r : P} {d : Nat} {a b : Term 3}
    (hl : l.eval (env s (formulaCode A) d) = term a)
    (hr : r.eval (env s (formulaCode A) d) = term b) :
    (assemble l r).eval (env s (formulaCode A) d) =
      term (TreeScan.node (Cert.header (val (form A)) value frame (Cert.pointer evidence)) a b) := by
  rw [assemble,Target.binaryEq,glue,Target.binaryEq,Target.binaryEq,quotedEq,Target.cEq,hl,hr]
  rfl

def first : P :=
  choose 9 (descend (fetch Target.l W) frame (lhs value) (lhs evidence))
    (choose 10 (descend (fetch Target.raw W) (Env.extended false frame (lhs value)) (rhs value) (lhs evidence))
      (choose 11 (descend (fetch Target.raw W) (Env.extended true frame (lhs value)) (rhs value) (lhs evidence))
        empty))

def second : P :=
  choose 9 (descend (fetch Target.r W) frame (rhs value) (rhs evidence)) empty

def step : P := assemble first second
def build := (Indexed.scan step).apply₂ (.proj 0 : Program 1) (.zero 1)

theorem recursiveValue (A : Aux.F) (d : Nat) :
    atKey step (formulaCode A) d = term (template A) := by
  induction A with
  | conj A B ha hb =>
    rw [Indexed.evalScan,template,NumericLift.rebuild]
    apply assembleEq (.conj A B)
    · simp only [formulaCode,first,choice,↓reduceIte]
      exact descendEq ((previousL ..).trans ha) _ _ _
    · simp only [formulaCode,second,choice,↓reduceIte]
      exact descendEq ((previousR ..).trans hb) _ _ _
  | ex A h =>
    rw [Indexed.evalScan,template,NumericLift.rebuild]
    apply assembleEq (.ex A)
    · rw [formulaCode,first,choice,ite_eq_right (by decide),choice,ite_eq_left (by decide)]
      exact descendEq ((Target.previous ..).trans h) _ _ _
    · rw [formulaCode,second,choice,ite_eq_right (by decide),empty,Target.cEq]
  | exN A h =>
    rw [Indexed.evalScan,template,NumericLift.rebuild]
    apply assembleEq (.exN A)
    · rw [formulaCode,first,choice,ite_eq_right (by decide),choice,ite_eq_right (by decide),choice,ite_eq_left (by decide)]
      exact descendEq ((Target.previous ..).trans h) _ _ _
    · rw [formulaCode,second,choice,ite_eq_right (by decide),empty,Target.cEq]
  | _ =>
    rw [Indexed.evalScan,template]
    simp only [NumericLift.rebuild]
    apply assembleEq (s := step) (l := first) (r := second) (d := d)
    · rw [formulaCode,first,choice,ite_eq_right (by decide),choice,ite_eq_right (by decide),choice,ite_eq_right (by decide),empty,Target.cEq]
    · rw [formulaCode,second,choice,ite_eq_right (by decide),empty,Target.cEq]

theorem exactCode (A : Aux.F) :
    build.eval (Fin.cases (formulaCode A) Fin.elim0) = term (template A) :=
  (SourceProgram.rootEval _ _).trans (recursiveValue A 0)

def instantiate (f x y z : Term n) :=
  Term.unary CompileTerm.compiler
    (.binary MenuSub.applyList (.unary build f) (Scan.cons x (Scan.cons y (Scan.cons z .zero))))

theorem applied {A : Aux.F} {x y z f : Term n} {v a c : Term m} (ρ : Fin n → Nat)
    (h : Pattern.eval ρ f = formulaCode A) (hv : Pattern.eval ρ x = term v)
    (ha : Pattern.eval ρ y = term a) (hc : Pattern.eval ρ z = term c) :
    Pattern.eval ρ (instantiate f x y z) = program (Test.term (NumericLift.rebuild A v a c)) := by
  refine CompileTerm.applied (x := .binary MenuSub.applyList (.unary build f)
    (Scan.cons x (Scan.cons y (Scan.cons z .zero)))) (t := NumericLift.rebuild A v a c) ρ ?_
  have e : Pattern.eval ρ (.unary build f) = term (template A) := by
    have e₀ (p : Program 1) : Pattern.eval ρ (.unary p f) = p.eval (Fin.cases (Pattern.eval ρ f) Fin.elim0) := rfl
    rw [e₀,h,exactCode]
  have a₀ (p : Program 2) (q r : Term n) :
      Pattern.eval ρ (.binary p q r) = p.eval (two (Pattern.eval ρ q) (Pattern.eval ρ r)) := rfl
  have l₀ : Pattern.eval ρ (Scan.cons x (Scan.cons y (Scan.cons z .zero))) = listCode term [v,a,c] := by
    rw [Pattern.consEval,Pattern.consEval,Pattern.consEval,hv,ha,hc]
    rfl
  rw [a₀,e,l₀,plug]

end TimeTravelZF.Arithmetic.Certificate.MinimumRebuildCode
