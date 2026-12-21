import TimeTravelZF.CertificateAdmissionChannels

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission.Verify
open Program Stopping Coding PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open TreeScan.Travel.Inputs
open TreeScan.Travel.Funding (required)
open Archive.Links (sourceF)
open Parameter.Gates
open Template (Row)
variable {n : Nat} {Γ : List (Formula n)} {S : Slot 2}
variable {p q : Program 1} {t x y z : Term n}
set_option maxHeartbeats 1200000

open Template (pairMove)
open SourceProgram.Checked.AllowanceRead (call)
open SourceProgram.Checked.NumeralOrder (bound)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Slot (compiled peak)
variable {Δ : List (Formula 2)} {a b c w g r u : Term 2}

open AnswerCode.Route.Compiler (permitted)
open SourceProgram.Checked.NumeralOrder (boundOk)
open SourceProgram.Checked.RankRead (grade charge)
open SourceProgram (value valueOk)
variable {i m f : Term 2}

def gateOk (ha : Proof Δ (symbolOk .one a)) (hb : Proof Δ (symbolOk .one b)) :
    Proof Δ (symbolOk .one (gateAt a b)) :=
  JournalCode.selectOk 1 ha ha (extraOk (meetOk (fixedSymbol Frozen.arithmeticTest)
    (lowerOk hb (fixedSymbol (Test.term amount)))))

def readOk (hr : Proof Δ (expression w r)) (u : Term 1) : Proof Δ (expression w (read r u)) :=
  Pattern.exprProof (assign r) (fun j => Fin.cases hr (fun i => Fin.elim0 i) j) u

def callOk (ha : Proof Δ (symbolOk .one a)) (hr : Proof Δ (expression w r)) :
    Proof Δ (expression w (call a r)) :=
  applicationOk ha (consArgs hr (nilArgs w))

def yesOk (ha : Proof Δ (symbolOk .one a)) (hr : Proof Δ (expression w r)) :
    Proof Δ (well w (yes a r)) :=
  equalsOk (callOk ha hr) (readOk hr .one)

def pricedAt (r : Term 2) := Pattern.form (atRow r) (Frozen.priced (.var 0))
def priceLaw : Proof (n := 1) [] (.imp (Frozen.priced (.var 0))
    (.eq (.unary Frozen.arithmeticTest (.var 0)) .one)) :=
  .impIntro ((Frozen.pricing _).give (.logical (.premise .zero)))

def testPrice (ctx : Proof Δ (envOk w g)) (hr : Proof Δ (expression w r))
    (h : Row Δ w g (pricedAt r)) : Row Δ w g (tested r) := by
  have args : ∀ j, Proof Δ (expression w (assign r j)) :=
    fun j => Fin.cases hr (fun i => Fin.elim0 i) j
  let l := Template.Standard.applyFixed (directValid args) (fromEnv ctx) priceLaw
  exact ⟨_,applyRow ctx (yesOk (fixedSymbol Frozen.arithmeticTest) hr) l.check h.check⟩

def applyGate (ctx : Proof Δ (envOk w g)) (hr : Proof Δ (expression w r))
    (ha : Proof Δ (symbolOk .one a)) (hb : Proof Δ (symbolOk .one b))
    (late : Row Δ w g (lateAt r)) (price : Row Δ w g (pricedAt r))
    (cap : Row Δ w g (bound (call b r) (read r amount))) :
    Row Δ w g (yes (gateAt a b) r) := by
  let l := deduction ctx hr ha hb
  let h := testPrice ctx hr price
  have out := yesOk (gateOk ha hb) hr
  have last := arrowOk (boundOk (callOk hb hr) (readOk hr amount)) out
  have first := arrowOk (yesOk (fixedSymbol Frozen.arithmeticTest) hr) last
  exact ⟨_,applyRow ctx out (applyRow ctx last (applyRow ctx first l.check late.check)
    h.check) cap.check⟩

end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
