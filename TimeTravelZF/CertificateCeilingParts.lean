import TimeTravelZF.CertificateCeilingAdd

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

open SourceProgram.Checked.NumeralOrder (boundOk leftMove)
open ClaimCode.Matching (headArgs)
open Slot.compiled (two fixed)
namespace Ceiling

def part (right : Bool) : Proof (n := 3) []
    (.imp (.eq (.var 0) (.binary .add (.var 1) (.var 2)))
      (lower (.var 0) (if right then .var 2 else .var 1))) := by
  refine .impIntro ?_
  have e : Proof [Formula.eq (.var (n := 3) 0) (.binary .add (.var 1) (.var 2))]
      (.eq (.var 0) (.binary .add (.var 1) (.var 2))) := .logical (.premise .zero)
  cases right
  · exact withinOf e.symmEq
  · exact withinOf ((addComm _ _).eqTrans e.symmEq)

def project (ctx : Proof Δ (envOk w g)) (hr : Proof Δ (expression w r))
    (ha : Proof Δ (symbolOk .one a)) (hb : Proof Δ (symbolOk .one b)) (right : Bool) :
    Row Δ w g (bound (call (plus a b) r) (call (if right then b else a) r)) := by
  have h := callOk (plusOk ha hb) hr
  have args : ∀ j, Proof Δ (expression w (headArgs (call (plus a b) r) (call a r) (call b r) j)) :=
    fun j => Fin.cases h (Fin.cases (callOk ha hr) (Fin.cases (callOk hb hr) (fun k => Fin.elim0 k))) j
  let l := Template.Standard.applyFixed (directValid args) (fromEnv ctx) (part right)
  let v := addition ctx hr ha hb
  cases right
  · exact ⟨_,applyRow ctx (boundOk h (callOk ha hr)) l.check v.check⟩
  · exact ⟨_,applyRow ctx (boundOk h (callOk hb hr)) l.check v.check⟩

def chainLaw : Proof (n := 3) [] (.imp (lower (.var 0) (.var 1))
    (.imp (lower (.var 1) (.var 2)) (lower (.var 0) (.var 2)))) :=
  .impIntro (.impIntro (TreeScan.extendBound (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))))

def chain (ctx : Proof Δ (envOk w g)) (ha : Proof Δ (expression w a))
    (hb : Proof Δ (expression w b)) (hc : Proof Δ (expression w c))
    (l : Row Δ w g (bound a b)) (m : Row Δ w g (bound b c)) : Row Δ w g (bound a c) := by
  have args : ∀ j, Proof Δ (expression w (headArgs a b c j)) :=
    fun j => Fin.cases ha (Fin.cases hb (Fin.cases hc (fun k => Fin.elim0 k))) j
  let law := Template.Standard.applyFixed (directValid args) (fromEnv ctx) chainLaw
  have out := boundOk ha hc
  exact ⟨_,applyRow ctx out (applyRow ctx (arrowOk (boundOk hb hc) out) law.check l.check) m.check⟩

end Ceiling
end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
