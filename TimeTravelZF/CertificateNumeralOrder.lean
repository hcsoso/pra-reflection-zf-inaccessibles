import TimeTravelZF.CertificateAllowanceCorrect

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation (lhsLt rhsLt)
open Descent (Spec room)
open Script.Scan (passLive needZero)
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}


open Inaccessible.Induction
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open TupleSyntax (positive transfer unmask mask bothAt zeroMask)
set_option maxHeartbeats 1000000


namespace NumeralOrder
open Template (Row Ambient pairMove)
open Walk (Action)
open AnswerCode.Route.Service (numeralStep)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p t : Term n}

open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (directValid)
open ClaimCode.Matching (headArgs)

open AllowanceRead (target)
open Translation (bin)
def bound (x y : Term n) :=
  equals (bin (program .add) y (bin (program .sub) x y)) x

def goal (i t : Term n) := bound (target (.binary .add t i)) (target t)

def boundOk (hx : Proof Δ (expression w x)) (hy : Proof Δ (expression w y)) :
    Proof Δ (well w (bound x y)) :=
  equalsOk (appTwo .add hy (appTwo .sub hx hy)) hx

def leftMove (h : Proof Δ (.eq x y)) (t : Term n) :
    Proof Δ (.eq (bound x t) (bound y t)) := by
  have e : Proof Δ (.eq (bin (program .sub) x t) (bin (program .sub) y t)) :=
    mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode h (.refl _))))
  exact pairMove 1 (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode e (.refl _)))))) h

def start (ctx : Proof Δ (envOk w g)) (t : Term n) : Row Δ w g (goal .zero t) := by
  let σ : Fin 1 → Term n := Fin.cases (target t) Fin.elim0
  have ok : ∀ j, Proof Δ (expression w (σ j)) :=
    fun j => Fin.cases (numeralOk w t) (fun k => Fin.elim0 k) j
  let r := Template.Standard.applyFixed (directValid ok) (fromEnv ctx)
    (show Proof (n := 1) [] (lower (.var 0) (.var 0)) from withinSelf _)
  exact r.cast (leftMove (mapOne Target.numerals (addZero t).symmEq) (target t))

def stepLaw : Proof (n := 2) [] (.imp (lower (.var 0) (.var 1))
    (lower (.unary .succ (.var 0)) (.var 1))) :=
  .impIntro (withinNext (.logical (.premise .zero)))

def advance (ctx : Proof Δ (envOk w g)) (r : Row Δ w g (goal i t)) :
    Row Δ w g (goal (.unary .succ i) t) := by
  let u := Term.binary .add t i
  let σ := slots (target u) (target t)
  have ok : ∀ j, Proof Δ (expression w (σ j)) :=
    fun j => Fin.cases (numeralOk w u) (Fin.cases (numeralOk w t) (fun k => Fin.elim0 k)) j
  let l := Template.Standard.applyFixed (directValid ok) (fromEnv ctx) stepLaw
  have out := boundOk (appOne .succ (numeralOk (Δ := Δ) w u)) (numeralOk w t)
  have e := (mapOne Target.numerals (addSucc (Δ := Δ) t i)).eqTrans (numeralStep u)
  exact Row.cast ⟨_,applyRow ctx out l.check r.check⟩ (leftMove e.symmEq _)

def ready (w g t : Term n) := Formula.conj (envOk w g) (expression w (target t))
def stepInput (i p w g t : Term n) :=
  Formula.conj (ready w g t) (Assembly.checked p w g (goal i t))

def baseTemplate :
    Row [ready (.var 0) (.var 1) (.var (n := 3) 2)] (.var 0) (.var 1) (goal .zero (.var 2)) := by
  let A := ready (.var 0) (.var 1) (.var (n := 3) 2)
  have h : Proof [A] A := .logical (.premise .zero)
  exact start h.conjLeft _

def stepTemplate :
    Row [stepInput (.var 0) (.var 1) (.var 2) (.var 3) (.var (n := 5) 4)]
      (.var 2) (.var 3) (goal (.unary .succ (.var 0)) (.var 4)) := by
  let A := stepInput (.var 0) (.var 1) (.var 2) (.var 3) (.var (n := 5) 4)
  have h : Proof [A] A := .logical (.premise .zero)
  exact advance h.conjLeft.conjLeft ⟨_,h.conjRight⟩

end NumeralOrder
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
