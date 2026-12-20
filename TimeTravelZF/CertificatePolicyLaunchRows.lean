import TimeTravelZF.CertificatePolicyInstall

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly Walk
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template
open Template.Standard (Stable Admissible Populated)
open HistoryInduction (Language Family member more instanceFor)
variable {m : Nat} {Δ : List (Formula 2)} {w g a : Term 2} {σ : Slots 2 m}
variable {L : Language}
variable (slot : Slot 2)

open Inaccessible.Induction.Provenance
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
variable {G : Ambient Δ w}


open Restart.Cutoff.Guarded



open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
open Inaccessible.Induction.Transfer.Funded (Model)
open Frozen (launchQueue contents stored)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode renaming branch → branchWord

def stackFull (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (Γ : List (Formula m)) : Populated (slot.stack ok v G Γ) := by
  cases Γ with
  | nil => exact u
  | cons A Γ => exact Standard.populated _ _

namespace Ports
variable (P : Ports) (k : Nat)

def threshold (k : Nat) :=
  max (formulaPeak Procedure.fieldSchema + 1) (formulaPeak (selectSchema k) + 1)

theorem seedRoom {d : Nat} (h : threshold k ≤ d) : SeedRoom k (P.slots k d) := by
  refine ⟨P.room k d,?_,?_⟩ <;> simp only [slots,threshold] at * <;> omega

def launchRows {d : Nat} (h : threshold k ≤ d)
    (ok : (P.slots k d).Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (M : Model) (Γ : List (Formula m))
    (p : Term m) (src : History.Row m) (t pc x log labels tape w₀ shelf ctx xs cs : Term m)
    (ready : Procedure (P.slots k d) Γ
      (Restart.available k (History.header (M.input k p)) src labels))
    (saved : Procedure (P.slots k d) Γ (stored M k (P.scanner k d) p log))
    (rows : Procedure (P.slots k d) Γ (startingRows M k (P.tickets k d) (P.replies k d)
      (P.scanner k d) p src t pc x log labels tape w₀ shelf ctx xs cs))
    (body : HistoryRow (Inaccessible.Induction.language k) Δ (.unary .succ (.unary .succ w))
      (P.endScope M k (launchQueue k) d σ ((P.slots k d).stack ok v G Γ)
        (Travel.pair p (contents src labels log (branchWord pc x w₀ ctx xs cs log shelf))) t)
      bottom) :
    HistoryRow (Inaccessible.Induction.language k) Δ w
      ((P.slots k d).language.stack σ (G.tail 0) Γ) bottom := by
  have e := (P.slots k d).stackEq ok v G Γ
  have seed := Row.history ((package (P.seedRoom k h) ready saved rows).run ok v G)
    (Inaccessible.Induction.language k)
  rw [← e]
  exact P.launch M k d ok v ((P.slots k d).stackFull ok v u Γ) p src labels log _ t
    (Frozen.initialWord pc x log labels tape w₀ shelf ctx xs cs) (by rw [e]; exact seed) body

end Ports

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
