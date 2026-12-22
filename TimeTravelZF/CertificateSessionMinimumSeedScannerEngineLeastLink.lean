import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineLeastStep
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
namespace Least

def value (x : Term n) := target (rendered (symbol x))

def liftLink (ctx : Proof Δ (envOk w g)) (x : Term n) :
    Link Δ w g (call Commute.targetLift (fun _ : Fin 1 => value x)) (value (.unary .succ x)) := by
  let v : Fin 1 → Term n := Fin.cases (rendered (symbol x)) Fin.elim0
  have e : nums v = (fun _ : Fin 1 => value x) := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    rfl
  have h := compile Commute.targetLift ctx v
  rw [e] at h
  exact cast h (.refl _) (mapOne Target.numerals (step x))

def endLink (ctx : Proof Δ (envOk w g)) (x : Term n) :
    Link Δ w g (GroupCode.value (.unary EmbeddedCode.least x)) (value x) := by
  have z := imageRead (closed (image Embed.closed) (Δ := Δ) (pair w g) x)
  have h := quoted ctx z
  have e : Proof Δ (.eq (.unary EmbeddedCode.least x) (shape (Pure.image (symbol x)))) :=
    (unaryComp EmbeddedCode.interpreted _ (Fin.cases x Fin.elim0) (.refl _)).eqTrans (interpreted _)
  exact cast h (runMove e.symmEq) (mapOne Target.numerals (renderOpen _).symmEq)

def zeroLink {G : Term 2} (ctx : Proof hypotheses (envOk width G)) :
    Link hypotheses width G TupleCode.omega (target (symbol .zero)) := by
  let v : Fin 0 → Term 2 := fun j => Fin.elim0 j
  let p := Quote.fixed ctx (σ := v) (fun j => Fin.elim0 j) zero.symmEq
  let u : Fin 1 → Term 2 := Fin.cases .zero Fin.elim0
  let r := compile EmbeddedCode.leastZF ctx u
  have e : Proof hypotheses (.eq (target .zero) (.numeral Base.Equations.literal)) := iterBase _ _
  have l : Proof hypotheses (.eq (call EmbeddedCode.leastZF (nums u)) (Pattern.expr v (symbol .zero))) :=
    mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (e.eqTrans (AnswerCode.exprEq (.zero (n := 0)))) (.refl _))))
  exact chain ctx (cast p (Expose.omega v) (.refl _)) (cast r l (.refl _))

def firstLink {G : Term 2} (ctx : Proof hypotheses (envOk width G)) :
    Link hypotheses width G (value .zero) (render TupleCode.omega) :=
  sym ctx (cast (renderLink ctx (zeroLink ctx)) (.refl _) (mapOne Target.numerals (renderOpen _).symmEq))

def changeHas (ctx : Proof Δ (envOk w g)) (hc : Proof Δ (expression w z)) (l : Link Δ w g x y)
    (h : Row Δ w g (Links.has x z)) : Row Δ w g (Links.has y z) := by
  let v := RootCut.four x y z x
  have ok : ∀ i, Proof Δ (expression w (v i)) :=
    Fin.cases l.left (Fin.cases l.right (Fin.cases hc (Fin.cases l.left (fun j => Fin.elim0 j))))
  have law : Proof (n := 4) [] (.imp (.eq (.var 0) (.var 1))
      (.imp (present (.var 2) (.var 0)) (present (.var 2) (.var 1)))) :=
    .impIntro (.impIntro (Transfer.Literal.member (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero))))
  let t := Links.liftTwo ctx ok law l.row
    ((congrArg (Row Δ w g) (Links.hasEq v (.var 0) (.var 2))).mp h)
  exact (congrArg (Row Δ w g) (Links.hasEq v (.var 1) (.var 2))).mpr t

end Least
end Embed
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
