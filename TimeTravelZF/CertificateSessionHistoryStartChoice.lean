import TimeTravelZF.CertificateParameterProcedure
import TimeTravelZF.CertificateGuardPorts
import TimeTravelZF.CertificateUnaryChannels
import TimeTravelZF.CertificateSessionMinimumProposal

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Launch
open Program PRLogic PRA Scan Assembly Stopping Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots)
open Template
open Template.Standard (Admissible)
open MinimumFold (Proposal)
open RootCode (guardTerm guardThree)
variable {m : Nat} {Δ : List (Formula 2)} {t : Slot 2} {h : Term 2}
set_option maxHeartbeats 500000

/-- A successful check installs a scanner and a menu together. Failure
    installs two fixed programs for which the same statement is provable. -/
structure TestPlan (m : Nat) where
  width : Nat
  goal : Program 3 → Program 1 → Formula m
  backup : Program 3
  menu : Program 1
  same : ∀ {Ξ : List (Formula 2)} {U V : Slot 2} (τ : Slots 2 m),
    U.arity = width → V.arity = width → ∀ {p q : Program 3} {f g : Program 1},
      Proof Ξ (.eq (U.code p) (V.code q)) → Proof Ξ (.eq (U.code f) (V.code g)) →
      Proof Ξ (.eq (U.form τ (goal p f)) (V.form τ (goal q g)))
  safe : ∀ {U : Slot 2}, U.arity = width → Procedure U [] (goal backup menu)

structure Symbols where
  scan : Term 2
  gate : Term 2

namespace Symbols
variable (c : Symbols) (K : TestPlan m)

def view : Slot 2 :=
  ⟨K.width, fun _ => guardThree c.scan, fun _ => c.gate⟩

def good : (c.view K).Good Δ := fun _ => RootCode.guardThreeOk _

def head := marker (c.view K).arity
def unary := unaryMark (.zero (c.view K).arity)
def statement (τ : Slots 2 m) :=
  (c.view K).form τ (K.goal (c.head K) (c.unary K))

def link (a : t.arity = K.width) (ok : t.Good Δ) (τ : Slots 2 m) (q : Program 3) (f : Program 1)
    (s : Proof Δ (.eq c.scan (t.code q))) (r : Proof Δ (.eq c.gate (t.code f))) :
    Proof Δ (.eq (c.statement K τ) (t.form τ (K.goal q f))) := by
  have scanOk := (mapTwo Symbol.valid s (.refl _)).eqTrans (Slot.valid ok q)
  have gateOk := (mapTwo Symbol.valid r (.refl _)).eqTrans (Slot.valid ok f)
  refine K.same τ (U := c.view K) (V := t) rfl a (p := c.head K) (f := c.unary K) ?_ ?_
  · rw [head,replaceMarker]
    exact (RootCode.yes _ _ scanOk).eqTrans s
  · rw [unary,markCode]
    exact (RootCode.yes _ _ gateOk).eqTrans r

def offer (L : HistoryInduction.Language) (τ : Slots 2 m) (w g code : Term 2) : Proposal L 2 :=
  ⟨cons c.scan c.gate,code,w,g,c.statement K τ⟩

def select (test : Term 2) : Symbols :=
  let t := c.view K
  ⟨guardTerm test (t.code (c.head K)) (t.code K.backup),
   guardTerm test (t.code (c.unary K)) (t.code K.menu)⟩

def accept (τ : Slots 2 m) (pass : Proof Δ (.eq h .one)) :
    Proof Δ (.eq ((c.select K h).statement K τ) (c.statement K τ)) :=
  (c.select K h).link K rfl (c.good K) τ (c.head K) (c.unary K)
    (RootCode.yes _ _ pass) (RootCode.yes _ _ pass)

def decline (τ : Slots 2 m) (fail : Proof Δ (Formula.eq h .one).neg) :
    Proof Δ (.eq ((c.select K h).statement K τ)
      ((c.view K).form τ (K.goal K.backup K.menu))) :=
  (c.select K h).link K rfl (c.good K) τ K.backup K.menu
    (RootCode.no _ _ fail) (RootCode.no _ _ fail)

def certified (L : HistoryInduction.Language) (τ : Slots 2 m) (w g code : Term 2)
    (v : Admissible Δ τ w) (G : Ambient Δ w)
    (ctx : Proof (Formula.eq (c.offer K L τ w g code).test .one :: Δ) (.eq g (G.tail 0))) :
    HistoryRow L Δ w (G.tail 0) ((c.select K (c.offer K L τ w g code).test).statement K τ) := by
  let P := c.offer K L τ w g code
  let A := Formula.eq P.test .one
  refine P.certify (fun _ => ?_) (fun _ => ?_)
  · have ok := c.accept K (Δ := A :: Δ) (h := P.test) τ (.logical (.premise .zero))
    exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode ctx ok.symmEq)
  · have base := Row.history ((K.safe (U := c.view K) rfl).run (c.good K) v G) L
    have no := c.decline K (Δ := A.neg :: Δ) (h := P.test) τ (.logical (.premise .zero))
    exact HistoryRow.cast ⟨base.code, PRA.under _ base.check⟩ no.symmEq

theorem unchanged {ρ : Fin 2 → Nat} {q : Program 3} {f : Program 1}
    (scan : Pattern.eval ρ c.scan = program q)
    (key : Pattern.eval ρ c.gate = program f)
    (pass : Pattern.eval ρ h = 1) :
    Pattern.eval ρ (c.select K h).scan = program q ∧
    Pattern.eval ρ (c.select K h).gate = program f := by
  simp only [select,head,unary,replaceMarker,markCode]
  exact ⟨(RootCode.guarded ρ _ _ pass).trans (RootCode.guardThreeEval ρ scan),
    (RootCode.guarded ρ _ _ pass).trans (RootCode.gateEval ρ key)⟩

end Symbols


end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Launch
