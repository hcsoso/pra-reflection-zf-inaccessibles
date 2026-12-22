import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineArgLink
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

def atomLink (ctx : Proof Δ (envOk w g)) (i : Term n) :
    Link Δ w g (GroupCode.sameSlot i) (target (s i)) := by
  let x := Term.unary .succ i
  let a := Term.unary (Source.atomP ZF.Bisimulation.same) (Rename.key x .zero)
  have z : Proof Δ (holds test (pair w g) a) := BodyInduction.move
    (substituteTemplate _ same_scoped x .zero) (Embed.fixed Embed.closed _ _ _)
  have e : Proof Δ (.eq (.unary EmbeddedCode.sameP (Rename.key x .zero)) (shape a)) :=
    (unaryComp EmbeddedCode.symbol _ (Fin.cases (Rename.key x .zero) Fin.elim0) (.refl _)).eqTrans
      (symbolic _)
  have u : Proof Δ (.eq (s i) (embedded a)) :=
    (renderOpen _).eqTrans (mapOne TriggerKeys.embedCode (translateAtom
      (Source.atomP templates.equality) (Source.atomP templates.membership) 0 (by decide) x .zero))
  exact cast (quoted ctx z) (runMove e.symmEq) (mapOne Target.numerals u.symmEq)

def rewriteTerm (ctx : Proof Δ (envOk w g)) (v u : Fin m → Term n)
    (h : ∀ j, Link Δ w g (v j) (u j)) (t : Term m) :
    Link Δ w g (Pattern.expr v t) (Pattern.expr u t) := by
  match t with
  | .var j => exact h j
  | .app f xs =>
    exact replaceAll ctx f (xs := fun j => Pattern.expr v (xs j))
      (ys := fun j => Pattern.expr u (xs j)) (fun j => rewriteTerm ctx v u h (xs j))


theorem oneSlot (v : Fin 2 → Term n) : Pattern.expr v (s (.var 1)) =
    Pattern.expr (fun _ : Fin 1 => v 1) (s (.var 0)) := by
  have h : (s (.var (n := 1) 0)).subst (fun _ => .var (n := 2) 1) = s (.var 1) := by
    simp only [s,rendered,joinCode,tagTerm,Term.subst_unary,Term.subst_binary,Term.subst_zero,Pattern.substNum]
    rfl
  rw [← h,plugged]
  rfl

open RootCut (four)
theorem pairSlot (v : Fin 2 → Term n) :
    Pattern.expr (four (Pattern.expr v (.var 0)) (Pattern.expr v (s (.var 1)))
      (Pattern.expr v (.var 0)) (Pattern.expr v (s (.var 1)))) (GroupCode.pattern (.var 0) (.var 1)) =
    Pattern.expr v (rep (.var 0) (.var 1)) := by
  rw [Links.onFour]
  simp only [rep,GroupCode.pattern,Literal.numeral,joinCode,tagTerm,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Pattern.substNum]
  rfl


def applied (ctx : Proof Δ (envOk w g)) (i : Term n) :
    Link Δ w g (Pattern.expr (fun _ : Fin 1 => target i) (s (.var 0))) (target (s i)) := by
  have e : (s (.var (n := 1) 0)).subst (fun _ => i) = s i := by
    simp only [s,rendered,joinCode,tagTerm,Term.subst_unary,Term.subst_binary,Term.subst_zero,Pattern.substNum]
    rfl
  have t := evaluate ctx (fun _ : Fin 1 => i) (s (.var 0))
  rw [e] at t
  exact t

def fourLink (ctx : Proof Δ (envOk w g)) (h : Proof Δ (expression w x)) (l : Link Δ w g y z) :
    Link Δ w g (Pattern.expr (four x y x y) (GroupCode.pattern (.var 0) (.var 1)))
      (Pattern.expr (four x z x z) (GroupCode.pattern (.var 0) (.var 1))) :=
  rewriteTerm ctx (four x y x y) (four x z x z)
    (Fin.cases (Quote.same ctx h) (Fin.cases l (Fin.cases (Quote.same ctx h)
      (Fin.cases l (fun j => Fin.elim0 j))))) (GroupCode.pattern (.var 0) (.var 1))

def endLink (ctx : Proof Δ (envOk w g)) (i : Term n) (h : Proof Δ (expression w (GroupCode.param i))) :
    Link Δ w g (GroupCode.argument i) (value (GroupCode.param i) i) := by
  let v := Scan.slots (GroupCode.param i) (target i)
  have e : Link Δ w g (Pattern.expr v (s (.var 1))) (target (s i)) := by
    rw [oneSlot]
    exact applied ctx i
  have l := chain ctx (atomLink ctx i) (sym ctx e)
  unfold value
  rw [← pairSlot]
  exact fourLink ctx h l

end Arg
end Embed
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
