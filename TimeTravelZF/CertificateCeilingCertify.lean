import TimeTravelZF.CertificateCeilingBudget

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission.Verify
open PRLogic PRA
variable {Ξ₀ : List (Formula 2)}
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

open AnswerCode.Route.Service (source ρ)
open AnswerCode.Route.Compiler.Layout (localInputs)
open AnswerCode.Route.Plan (catalogue)
open AnswerCode.Route.Enumeration (descend)
open Admission.Verify.Issue (Accepted fill cleanAt screen prepare)
variable {i d f pages board : Term 2} {τ : Fin 8 → Term 2}

def transferLaw : Proof (n := 3) [] (.imp (.eq (.var 0) (.var 1))
    (.imp (lower (.var 1) (.var 2)) (lower (.var 0) (.var 2)))) :=
  .impIntro (.impIntro (TreeScan.replaceBound (Proof.symmEq (.logical (.premise (.succ .zero))))
    (.refl _) (.logical (.premise .zero))))

def transfer (ctx : Proof Δ (envOk w g)) (ha : Proof Δ (expression w a))
    (hb : Proof Δ (expression w b)) (hc : Proof Δ (expression w c))
    (eq : Row Δ w g (equals a b)) (p : Row Δ w g (bound b c)) : Row Δ w g (bound a c) := by
  have args : ∀ j, Proof Δ (expression w (headArgs a b c j)) :=
    fun j => Fin.cases ha (Fin.cases hb (Fin.cases hc (fun k => Fin.elim0 k))) j
  let law := Template.Standard.applyFixed (directValid args) (fromEnv ctx) transferLaw
  have out := boundOk ha hc
  exact ⟨_,applyRow ctx out (applyRow ctx (arrowOk (boundOk hb hc) out) law.check eq.check) p.check⟩

def certify [Rooted Ξ₀] (z : Uniform.Fields) (k : Nat)
    (ctx : Proof Ξ₀ (envOk w g)) (args : ∀ j, Proof Ξ₀ (expression w (τ j)))
    (hp : Proof Ξ₀ (expression w pages)) (hb : Proof Ξ₀ (expression w board))
    (pos : Proof Ξ₀ (AnswerCode.Route.Enumeration.position (catalogue source) d (cons .one f)))
    (valid : Proof Ξ₀ (Bounds.inForm i (cons .one f)))
    (page : Row Ξ₀ w g (Admission.Verify.Issue.covers (τ 3) (cons .one f)))
    (hr : Proof Ξ₀ (expression w r)) (e : Row Ξ₀ w g (bound (τ 0) (amountAt k r))) :
    Accepted Ξ₀ z w g (Admission.Verify.Issue.entry k (fill τ f d)) f d ×
    Row Ξ₀ w g (cleanAt (screen k pages board) (fill τ f d) f) ×
    Row Ξ₀ w g (bound (τ 0) (due f)) := by
  let p := prepare z k ctx args hp hb pos valid page
  have child := AnswerCode.Route.Enumeration.child pos (AnswerCode.Route.Enumeration.negative f)
  let cost := cover k ctx hr child (Bounds.transport (Bounds.negativeArity f) valid)
  exact ⟨p.1,p.2,chain ctx (args 0) (amountValid k hr) (dueOk w f) e cost⟩

end Ceiling
end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
