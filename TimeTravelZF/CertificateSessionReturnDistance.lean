import TimeTravelZF.CertificateRouteAddresses

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate Launch.BankSeed.Numerals
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000

namespace Distance



/-- Only the two payloads affect this argument. In particular no marked
symbol inside the command, source or header has to be unfolded. -/
def travelDraw (k : Nat) (t a b : Term n) := addMove k (addMove k t .travel a) .draw b

def properLaw (σ : Fin 5 → Term n) :=
  Formula.imp (History.extendsBy (σ 0) (σ 1) (σ 2))
    (.eq (.binary Inaccessible.proper (σ 0) (travelDraw 0 (σ 1) (σ 3) (σ 4))) .one)

def properProof (σ : Fin 5 → Term n) : Proof [] (properLaw σ) := by
  refine .impIntro ?_
  have h : Proof [History.extendsBy (σ 0) (σ 1) (σ 2)]
      (History.extendsBy (σ 0) (σ 1) (σ 2)) := .logical (.premise .zero)
  have first := History.extendTape (act := .travel) (k := 0) (a := σ 3) (.refl _) h
  exact properDistance (History.extendTape (act := .draw) (k := 0) (a := σ 4) (.refl _) first)

theorem properSub (σ : Fin 5 → Term n) :
    (properLaw Term.var).subst σ = properLaw σ := by
  simp only [properLaw,History.extendsBy,travelDraw,addMove,Source.cell,plus,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Action.tag,Term.subst_zero,
    Term.subst]
  all_goals rfl

def proper (gt : 3 < slot.arity) (k : Nat) (x t i a b : Term n) :
    Procedure slot Δ (.imp (History.extendsBy x t i)
      (.eq (.binary Inaccessible.proper x (travelDraw k t a b)) .one)) := by
  let σ : Fin 5 → Term n := Fin.cases x (Fin.cases t (triple i a b))
  have small : Slot.formulaPeak (properLaw Term.var) < 4 := by decide
  have r : Procedure slot Δ ((properLaw Term.var).subst σ) :=
    .fixed σ (properProof _) (Nat.lt_of_lt_of_le small gt)
  rw [properSub] at r
  exact r

open TreeScan.Travel.Inputs
open TreeScan.Travel.Inputs.Annotation (keyDot markDot)
open Inaccessible.Induction.Provenance

def afterReturn (gt : 3 < slot.arity) (k : Nat) (cfg : History.Header n) (src : History.Row n)
    (c prev i : Term n) :
    Procedure slot Δ (.imp (History.extendsBy prev src.tape i)
      (.eq (.binary Inaccessible.proper prev (nextRow k cfg src c).tape) .one)) :=
  proper gt k prev src.tape i
    (Sequence.Journey.addr (keyDot (receiver c)) (markDot (receiver c))
      (markDot (receiver c)) (Annotation.origin (receiver c))) (Series.Dynamic.batchCode .one)

end Distance
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded