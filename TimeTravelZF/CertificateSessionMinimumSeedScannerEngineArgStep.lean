import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineFamilyLeast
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

def s (x : Term n) := rendered (joinCode 0 (.unary .succ x) .zero)
def rep (i x : Term n) := GroupCode.pattern i (s x)

def step (i x : Term n) : Proof Δ (.eq (.unary Commute.targetLift (rep i x)) (rep i (.unary .succ x))) := by
  apply TreeScan.Witness.lifted
  apply TreeScan.Witness.ex
  apply TreeScan.Witness.conj
  · intro r k _ lev dat
    have z := (mapThree (underBinders liftIndex) (.refl .zero) lev dat).eqTrans
      (fixedSlot liftIndex _ (upperOf (zeroAdd .one)))
    exact (Rename.Target.atRow liftIndex _ _ r k).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (.refl _) z))
  · intro r k room lev dat
    have z := (mapThree (underBinders liftIndex) (.refl .zero) lev dat).eqTrans
      (fixedSlot liftIndex _ (upperOf (zeroAdd .one)))
    have f := (mapThree (underBinders liftIndex) (.refl (.unary .succ x)) lev dat).eqTrans
      (shiftFree _ (incBound (withinOf (zeroAdd x))))
    exact (Rename.Target.atRenderedAtom liftIndex 0 (by decide) (.unary .succ x) .zero r k room).eqTrans
      (mapOne (Source.render templates) (mapTwo .nodeCode (.refl _) (mapTwo .pairCode f z)))

def zero (i : Term n) : Proof Δ (.eq (Literal.rep i 0) (rep i .zero)) := by
  have e := Diag.quoteRenamed (Δ := Δ) (slots .zero (.zero (n := n))) (ZF.push 1 (ZF.push 0 id)) (Rename.template 0)
  rw [Diag.pairSlots] at e
  exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode (.refl _) (e.eqTrans (renderAtom 0 (by decide) .one .zero).symmEq)))

end Arg
end Embed
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
