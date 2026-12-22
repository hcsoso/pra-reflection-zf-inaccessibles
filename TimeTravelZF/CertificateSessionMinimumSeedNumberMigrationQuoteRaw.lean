import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteLaw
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
def vec (i e a : Term n) : Fin 6 → Term n := Fin.cases (target i) (Fin.cases (target e)
  (Fin.cases (Fold.bag i) (Fin.cases a (Fin.cases (target (body i e))
    (Fin.cases (Fold.run i a) Fin.elim0)))))

def vecOk (le : Proof Δ (lower w (.unary .succ i))) (ha : Proof Δ (expression w a)) (e : Term n) :
    ∀ j, Proof Δ (expression w (vec i e a j)) := by
  have l := (packedAt (program .nodeCode) (fun {_ _} => fixedSymbol .nodeCode) w i).impElim le
  have r := ((Matrix.prove w i a).impElim ha).impElim le
  exact Fin.cases (numeralOk _ _) (Fin.cases (numeralOk _ _) (Fin.cases l
    (Fin.cases ha (Fin.cases (numeralOk _ _) (Fin.cases r (fun j => Fin.elim0 j))))))

def condition (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (Uniform.admissible i x)) (a : Term n) :
    Row Δ w g (Pattern.form (direct (vec i x a)) (Uniform.admissible (.var 0) (.var 1))) := by
  have r := (compile Uniform.scopeTest ctx (slots i x)).row
  have e := (mapOne Target.numerals ok).eqTrans ((numeralStep .zero).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (quoteZero (xs := vec i x a)) (.refl _))))))
  exact r.cast (pairMove 1 (.refl _) e)

def conclusion (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (Uniform.admissible i x))
    (le : Proof Δ (lower w (.unary .succ i)))
    (ma : Link Δ w g a (target (body i x))) :
    Row Δ w g (Pattern.form (direct (vec i x a)) (resultAt (.var 1) (.var 2) (.var 5))) := by
  let v := directValid (vecOk le ma.left x)
  have p := Template.Standard.applyFixed v (ClaimCode.Path.fromEnv ctx)
    (law (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
  have c := condition ctx ok a
  have d := (compile (ArithmeticTranslation.bodyAt valuePair) ctx (slots i x)).row
  have t := Fold.row (w := w) (g := g) (a := a) (i := i)
    (Proof.conjIntro ctx (.conjIntro ma.left le))
  let o := Pattern.formProof v.valid (resultAt (.var 1) (.var 2) (.var 5))
  let r := arrowOk (Pattern.formProof v.valid (Fold.law (.var 2) (.var 3) (.var 0) (.var 5))) o
  let u := arrowOk (equalsOk ma.left ma.right) r
  let h := arrowOk (Pattern.formProof v.valid (.eq (body (.var 0) (.var 1)) (.var 4))) u
  exact ⟨_,applyRow ctx o (applyRow ctx r (applyRow ctx u (applyRow ctx h p.check c.check)
    d.check) ma.row.check) t.check⟩

end Expose
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote