import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteClosed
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

namespace Fold
def bag (i : Term n) := Term.unary Target.tuple i
def run (i a : Term n) := Term.binary blocks i a
def len (x : Term n) := Term.unary tupleLength x
def law (x a i b : Term m) := Formula.conj (.eq (len x) i) (.eq (specializeAt x a) b)
def proofAt (x a i b : Term n) :=
  Pattern.form (direct (four x a i b)) (law (.var 0) (.var 1) (.var 2) (.var 3))
def goal (i a : Term n) := proofAt (bag i) a (target i) (run i a)

def trans {a b : Fin m → Term n} (h : ∀ i, Proof Δ (.eq (a i) (b i))) (x : Term m) :
    Proof Δ (.eq (Pattern.expr a x) (Pattern.expr b x)) := by
  match x with
  | .var j => exact h j
  | .app p xs =>
    exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (Slot.argsEq (xs := fun j => Pattern.expr a (xs j)) (ys := fun j => Pattern.expr b (xs j))
        (fun j => trans h (xs j)))))

def move {t c u v : Term n} (l : Proof Δ (.eq x t)) (e : Proof Δ (.eq a c))
    (j : Proof Δ (.eq i u)) (r : Proof Δ (.eq b v)) :
    Proof Δ (.eq (proofAt x a i b) (proofAt t c u v)) := by
  have h : ∀ k, Proof Δ (.eq (four x a i b k) (four t c u v k)) :=
    Fin.cases l (Fin.cases e (Fin.cases j (Fin.cases r (fun k => Fin.elim0 k))))
  exact pairMove 2 (pairMove 1 (trans h (len (.var 0))) j)
    (pairMove 1 (trans h (specializeAt (.var 0) (.var 1))) r)

def bagEq (i : Term n) :
    Proof Δ (.eq (bag (.unary .succ i))
      (Translation.bin (program .nodeCode) (cons .zero (.unary .succ i)) (bag i))) := by
  let xs := slots i (bag i)
  have p : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have r : Proof Δ (.eq (.app (.proj 1) xs) (bag i)) := .equation (.proj 1 xs)
  exact (iterStep _ _ i).eqTrans (binaryAt _ (wrapAt 0 (unaryComp .succ _ xs p)) r)

def start (ctx : Proof Δ (envOk w g)) (ha : Proof Δ (expression w a)) :
    Row Δ w g (goal .zero a) := by
  let σ := fun _ : Fin 1 => a
  have h : Proof [] (law (.zero (n := 1)) (.var 0) .zero (.var 0)) :=
    .conjIntro countNil (nilTuple _)
  have v := Template.Standard.applyFixed (directValid (xs := σ) (fun _ => ha))
    (ClaimCode.Path.fromEnv ctx) h
  have r := (recBase (Δ := Δ) a (.proj 0) (TupleCode.stepFor layer)).eqTrans (.equation (.proj 0 _))
  have l : Proof Δ (.eq (bag .zero) (Pattern.expr σ .zero)) :=
    (iterBase _ _).eqTrans (ClaimCode.Matching.numeralBase.symmEq.eqTrans quoteZero)
  exact v.cast (move (a := a) l.symmEq (.refl _) (quoteZero (xs := σ)).symmEq r.symmEq)

def growLaw (x a i b j : Term m) :
    Proof [] (.imp (law x a i b) (law (cons j x) a (.unary .succ i) (TupleCode.frame j b))) := by
  have h : Proof [law x a i b] (law x a i b) := .logical (.premise .zero)
  exact .impIntro (.conjIntro ((countNode j x).eqTrans (mapOne .succ h.conjLeft))
    ((snocTuple j x a).eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .pairCode (.refl _) h.conjRight)))))

end Fold
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote