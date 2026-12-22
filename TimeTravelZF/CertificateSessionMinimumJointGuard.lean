import TimeTravelZF.CertificateSessionHistoryStartPrepared
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold
open Program Stopping Coding PRLogic PRA Scan Assembly HistoryInduction
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
open Template (HistoryRow)
variable {n : Nat} {Δ : List (Formula n)} {L : Language}


variable {x y : Term n}

/-- One scanner is selected for both contexts. -/
def joint (x y : Term n) := RootCode.guardTerm x y .zero

def jointLeft (h : Proof Δ (.eq (joint x y) .one)) : Proof Δ (.eq x .one) := by
  refine TreeScan.Orient.split (.eq x .one) (.logical (.premise .zero)) ?_
  have z := RootCode.no (Δ := (Formula.eq x .one).neg :: Δ) (x := x)
    y .zero (.logical (.premise .zero))
  exact .absurd (.impElim (.succNotZero .zero) ((PRA.under _ h).symmEq.eqTrans z))

def jointRight (h : Proof Δ (.eq (joint x y) .one)) : Proof Δ (.eq y .one) :=
  (RootCode.yes y .zero (jointLeft h)).symmEq.eqTrans h

theorem jointEq {ρ : Fin n → Nat} (hx : Pattern.eval ρ x = 1) (hy : Pattern.eval ρ y = 1) :
    Pattern.eval ρ (joint x y) = 1 := (RootCode.guarded ρ y .zero hx).trans hy

namespace Proposal
variable (p : Proposal L n)

def restrict (flag : Term n) {w g a : Term n}
    (yes : let Γ := Formula.eq flag .one :: Δ
           Proof Γ (.eq flag .one) →
           Proof Γ (.eq p.test .one) × Proof Γ (.eq p.expected (seq w g a)))
    (no : let Γ := (Formula.eq flag .one).neg :: Δ
          Proof Γ (Formula.eq flag .one).neg → HistoryRow L Γ w g a) :
    HistoryRow L Δ w g a := by
  let B := Formula.eq flag .one
  let alt := no (.logical (.premise .zero))
  refine ⟨RootCode.guardTerm flag p.code alt.code, TreeScan.Orient.split B ?_ ?_⟩
  · have h : Proof (B :: Δ) B := .logical (.premise .zero)
    have e := RootCode.yes p.code alt.code h
    exact (mapOne (course (Scan.step (rules L).scanner)) e).eqTrans
      ((p.take (yes h).1).check.eqTrans (yes h).2)
  · have h : Proof (B.neg :: Δ) B.neg := .logical (.premise .zero)
    exact (mapOne (course (Scan.step (rules L).scanner)) (RootCode.no p.code alt.code h)).eqTrans alt.check

end Proposal
end TimeTravelZF.Arithmetic.Certificate.MinimumFold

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


namespace Symbols
variable (c : Symbols) (K : TestPlan m)

def restricted (L : HistoryInduction.Language)
    (τ : Slots 2 m) (w g code flag : Term 2)
    (v : Admissible Δ τ w) (G : Ambient Δ w)
    (pass : let Γ := Formula.eq flag .one :: Δ
            Proof Γ (.eq flag .one) →
            Proof Γ (.eq (c.offer K L τ w g code).test .one) × Proof Γ (.eq g (G.tail 0))) :
    HistoryRow L Δ w (G.tail 0) ((c.select K flag).statement K τ) := by
  let P := c.offer K L τ w g code
  refine P.restrict flag (fun h => ?_) (fun h => ?_)
  · exact ⟨(pass h).1,mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (pass h).2 (c.accept K τ h).symmEq)⟩
  · have base := Row.history ((K.safe (U := c.view K) rfl).run (c.good K) v G) L
    exact HistoryRow.cast ⟨base.code, PRA.under _ base.check⟩ (c.decline K τ h).symmEq

end Symbols
end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Launch
