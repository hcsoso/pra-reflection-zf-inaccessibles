import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineEmbedMatrix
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

def symbol (x : Term n) := Term.unary EmbeddedCode.leastZF x
def raw (x : Term n) := shapeTerm 0 (fun _ => x) (ZF.Omega.leastInductive 0)

def unfoldAt (x : Term n) : Proof Δ (.eq (symbol x) (raw x)) := by
  let v : Fin 1 → Term n := Fin.cases x Fin.elim0
  let op := Program.proj (1 : Fin 2)
  let y := omegaCode (n := n)
  have e : Proof Δ (.eq (TreeScan.Rename.act op (TreeScan.Rename.key y x) y .zero) x) :=
    (startAction op _ _ _).eqTrans (.equation (.proj 1 (slots .zero x)))
  exact (binaryComp (formulaRename op) _ _ v (fixedSyntax v (ZF.Omega.leastInductive 0))
    (.equation (.proj 0 v))).eqTrans ((TreeScan.Rename.launch op y x).eqTrans
      ((pureAction op).onTemplate _ (ZF.Omega.scoped_leastInductive (by decide : 0 < 1))
        (TreeScan.Rename.initial _ _) (matchesSlot e)))

def zero : Proof Δ (.eq (symbol .zero) omegaCode) := by
  let v : Fin 1 → Term n := Fin.cases (.zero (n := n)) Fin.elim0
  let op := Program.proj (1 : Fin 2)
  let y := omegaCode (n := n)
  have e : TreeScan.Rename.Matches Δ op y (TreeScan.Rename.key y .zero) 1 Term.numeral Term.numeral := by
    intro j hj
    have h : j = 0 := by omega
    subst j
    exact (startAction op _ _ _).eqTrans (.equation (.proj 1 (slots .zero .zero)))
  exact (binaryComp (formulaRename op) _ _ v (fixedSyntax v (ZF.Omega.leastInductive 0))
    (.equation (.proj 0 v))).eqTrans ((TreeScan.Rename.launch op y .zero).eqTrans
      ((pureAction op).onTemplate _ (ZF.Omega.scoped_leastInductive (by decide : 0 < 1))
        (TreeScan.Rename.initial _ _) e))

def step (x : Term n) : Proof Δ (.eq (.unary Commute.targetLift (rendered (symbol x)))
    (rendered (symbol (.unary .succ x)))) := by
  have s := ZF.Omega.scoped_leastInductive (by decide : 0 < 1)
  have r := Clauses.scope (Δ := Δ) (ZF.Omega.leastInductive 0) s (Clauses.covers (fun _ => x) 1)
  have m : TreeScan.Rename.Matches Δ liftIndex (raw x) (TreeScan.Rename.key (raw x) .zero) 1
      (fun _ => x) (fun _ => .unary .succ x) := fun _ _ => liftAt _ x
  have e := (liftStart (raw x)).eqTrans ((pureAction liftIndex).onTemplate _ s (TreeScan.Rename.initial _ _) m)
  exact (mapOne Commute.targetLift (mapOne (Source.render templates) (unfoldAt x))).eqTrans
    ((Commute.liftFormula r).symmEq.eqTrans
      (mapOne (Source.render templates) (e.eqTrans (unfoldAt _).symmEq)))

def closed {p₀ : Program 2} (C : Closed p₀) (z x : Term n) : Proof Δ (holds p₀ z (symbol x)) :=
  BodyInduction.move (unfoldAt x) (Embed.fixed C z _ _)

end Least
end Embed
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
