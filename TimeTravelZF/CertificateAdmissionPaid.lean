import TimeTravelZF.CertificateAdmissionApply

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

def sourceAt (r : Term 2) := read r (sourceF (.var 0))
def amountLaw : Proof (n := 3) [] (.imp (.eq (sourceF (.var 0)) (.var 1))
    (.imp (lower (.var 2) (.unary .succ (required (.var 1))))
      (lower (.var 2) (.unary .succ (required (sourceF (.var 0))))))) := by
  let A := Formula.eq (sourceF (.var (n := 3) 0)) (.var 1)
  let B := lower (.var (n := 3) 2) (.unary .succ (required (.var 1)))
  have h : Proof [B,A] A := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (TreeScan.replaceBound (.refl _)
    (mapOne .succ (mapOne .succ (mapOne gradeCode h.symmEq))) (.logical (.premise .zero))))

open ClaimCode.Matching (headArgs)
def atSource (ctx : Proof Δ (envOk w g)) (hr : Proof Δ (expression w r))
    (hb : Proof Δ (symbolOk .one b)) (hf : Proof Δ (expression w f))
    (src : Row Δ w g (equals (sourceAt r) f))
    (cap : Row Δ w g (bound (call b r) (successorCode (successorCode (grade f))))) :
    Row Δ w g (bound (call b r) (read r amount)) := by
  have u := callOk hb hr
  have args : ∀ j, Proof Δ (expression w (headArgs r f (call b r) j)) :=
    fun j => Fin.cases hr (Fin.cases hf (Fin.cases u (fun k => Fin.elim0 k))) j
  let l := Template.Standard.applyFixed (directValid args) (fromEnv ctx) amountLaw
  have out := boundOk u (readOk hr amount)
  have mid := arrowOk (boundOk u (appOne .succ (appOne .succ (appOne gradeCode hf)))) out
  exact ⟨_,applyRow ctx out (applyRow ctx mid l.check src.check) cap.check⟩

def admitAt (ctx : Proof Δ (envOk w g)) (hr : Proof Δ (expression w r))
    (ha : Proof Δ (symbolOk .one a)) (ok : Proof Δ (permitted m u f i))
    (src : Row Δ w g (equals (sourceAt r) (value f)))
    (late : Row Δ w g (lateAt r)) (price : Row Δ w g (pricedAt r)) :
    Row Δ w g (yes (gateAt a (.binary Fuel.allowance m u)) r) := by
  have hb := Fuel.allowanceOk (Δ := Δ) m u
  exact applyGate ctx hr ha hb late price
    (atSource ctx hr hb (valueOk _ _) src (charge ctx hr ok))

end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
