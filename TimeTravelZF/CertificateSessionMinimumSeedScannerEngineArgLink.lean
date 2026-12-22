import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineArgStep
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

open TreeScan.Rename (shapeTerm initial pureAction startAction fixedSyntax)
open Script.Counter (omegaCode)
open Script.Counter.Numerals (matchesSlot liftStart liftAt)
namespace Arg

open Transfer TreeScan.Rename
variable {i : Term n}

def value (x i : Term n) := Pattern.expr (Scan.slots x (target i)) (rep (.var 0) (.var 1))

theorem repSub (a b : Term 2) :
    (rep (.var 0) (.var 1)).subst (Scan.slots a b) = rep a b := by
  simp only [rep,s,GroupCode.pattern,Literal.numeral,rendered,tagTerm,joinCode,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Pattern.substNum]
  rfl

def moved {v : Fin 2 → Term n} {a b : Term 2} (ha : Proof Δ (.eq x (Pattern.expr v a)))
    (hb : Proof Δ (.eq (target i) (Pattern.expr v b))) :
    Proof Δ (.eq (value x i) (Pattern.expr v (rep a b))) := by
  have eq : ∀ j, Proof Δ (.eq (Scan.slots x (target i) j) (Scan.slots (Pattern.expr v a) (Pattern.expr v b) j)) :=
    Fin.cases ha (Fin.cases hb (fun j => Fin.elim0 j))
  have t := Carry.exprMove eq (rep (.var 0) (.var 1))
  rw [Carry.exprPair,repSub] at t
  exact t

def ok (h : Proof Δ (expression w x)) (i : Term n) :
    ∀ j, Proof Δ (expression w (Scan.slots x (target i) j)) :=
  Fin.cases h (Fin.cases (numeralOk _ _) (fun j => Fin.elim0 j))

def liftLink (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x)) (i : Term n) :
    Link Δ w g (Links.Inherit.lift (value x i)) (value x (.unary .succ i)) := by
  let v := Scan.slots x (target i)
  have e := moved (Δ := Δ) (v := v) (a := .var 0) (b := .unary .succ (.var 1))
    (x := x) (.refl _) (Carry.numberSucc i)
  exact cast (Quote.fixed ctx (ok hx i) (step (.var 0) (.var 1))) (.refl _) e.symmEq

def firstLink (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x)) :
    Link Δ w g (Pattern.expr (Scan.slots x (target .zero)) (Literal.rep (.var 0) 0)) (value x .zero) := by
  have e := moved (Δ := Δ) (v := Scan.slots x (target .zero)) (a := .var 0) (b := .zero)
    (x := x) (.refl _) quoteZero
  exact cast (Quote.fixed ctx (ok hx .zero) (zero (.var 0))) (.refl _) e.symmEq

def evaluate (ctx : Proof Δ (envOk w g)) (v : Fin m → Term n) (t : Term m) :
    Link Δ w g (Pattern.expr (nums v) t) (target (t.subst v)) := by
  match t with
  | .var j => exact Quote.same ctx (numeralOk _ _)
  | .app f xs =>
    exact chain ctx (replaceAll ctx f (xs := fun j => Pattern.expr (nums v) (xs j))
      (ys := nums (fun j => (xs j).subst v)) (fun j => evaluate ctx v (xs j))) (compile f ctx _)

end Arg
end Embed
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
