import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteFold
import TimeTravelZF.CertificateSessionMinimumBodyClosed
import TimeTravelZF.CertificateSessionMinimumSeedDenotationSum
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
open SeedDenotation (tagEq pairEq)
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open Matrix (shape)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
variable {p q a b : Term n}
open TreeScan.Travel.Inputs (Test.code Test.correct)
open BodyInduction (Closed holds)
open Script.Counter (specializeAt countNil countNode nilTuple snocTuple block)
open RootCut (four)
open TupleCode (blocks layer)
open SeedInput
variable {i : Term n}
open TreeScan
open Script.Scan (passLive needLive)
open Script.Counter (omegaCode wrapEq)
open Inaccessible

namespace Expose

def body (i x : Term n) := Term.binary (ArithmeticTranslation.bodyAt valuePair) i x

def unroll (ok : Proof Δ (Uniform.admissible i x)) (len : Proof Δ (.eq (Fold.len y) i))
    (a : Term n) (ma : Proof Δ (.eq (body i x) a)) :
    Proof Δ (.eq (.binary .conclusionAt x y) (block omegaCode (specializeAt y a))) := by
  let ts := slots x y
  have e : Proof Δ (.eq (.app (.proj 0) ts) x) := .equation (.proj 0 ts)
  have p : Proof Δ (.eq (.app (.proj 1) ts) y) := .equation (.proj 1 ts)
  have k := (unaryComp tupleLength _ ts p).eqTrans len
  have u := unaryComp ArityProgram.formulaArity _ ts e
  have v := (binaryComp (ArithmeticTranslation.bodyAt valuePair) _ _ ts k e).eqTrans ma
  have out := (binaryComp wrapTuple _ _ ts p v).eqTrans (wrapEq y a)
  have plus := (addSucc i .one (Δ := Δ)).eqTrans
    (mapOne .succ ((addSucc i .zero).eqTrans (mapOne .succ (addZero i))))
  have cap := (binaryComp .add _ _ ts k (numeralEquation ts 2)).eqTrans plus
  have diff := binaryComp .sub _ _ ts cap u
  have h := Bounds.initial ok
  have bound := diffLive (incBound (slotBound h))
  have z : Proof Δ (.eq (.app (.zero 2) ts) .zero) := .equation (.zero ts)
  exact (ternaryComp .ifZero _ _ _ ts u z (ternaryComp .ifZero _ _ _ ts diff z out)).eqTrans
    ((passLive (needLive h)).eqTrans (passLive bound))

def resultAt (e s b : Term m) :=
  Formula.eq (rendered (.binary .conclusionAt e s)) (rendered (block omegaCode b))

def law (i e s a v b : Term m) :
    Proof [] (.imp (Uniform.admissible i e) (.imp (.eq (body i e) v) (.imp (.eq a v)
      (.imp (Fold.law s a i b) (resultAt e s b))))) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro ?_)))
  let Γ := [Fold.law s a i b,Formula.eq a v,Formula.eq (body i e) v,Uniform.admissible i e]
  have h : Proof Γ (Fold.law s a i b) := .logical (.premise .zero)
  have m : Proof Γ (.eq (body i e) v) := .logical (.premise (.succ (.succ .zero)))
  have t : Proof Γ (.eq a v) := .logical (.premise (.succ .zero))
  have p : Proof Γ (Uniform.admissible i e) := .logical (.premise (.succ (.succ (.succ .zero))))
  have eq := unroll p h.conjLeft a (m.eqTrans t.symmEq)
  exact mapOne (Source.render ZF.Bisimulation.templates) (eq.eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (.refl _) h.conjRight))))

end Expose
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote