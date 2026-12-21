import TimeTravelZF.CertificatePolicyBranches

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



/-- Independent program codes for the controller, ticket search and continuation. -/
structure Ports where
  scan : Term 2
  ticket : Term 2
  reply : Term 2
  unary : Nat → Term 2 := fun _ => .zero
  /-- Leave space for fixed deductions selected after the controller is defined. -/
  minimumArity : Nat := 0

namespace Ports
variable (P : Ports) (k d : Nat)

def slots : Slot 2 :=
  ⟨max (max (capacity k) P.minimumArity) d, (fun
    | 0 => P.scan
    | 1 => P.ticket
    | _ => P.reply), P.unary⟩

def valid (hs : Proof Δ (symbolOk (.numeral 3) P.scan))
    (ht : Proof Δ (symbolOk (.numeral 3) P.ticket))
    (hr : Proof Δ (symbolOk (.numeral 3) P.reply)) : (P.slots k d).Good Δ
  | 0 => hs
  | 1 => ht
  | _+2 => hr

theorem fits : (P.slots k d).Compatible (Inaccessible.Induction.language k) := by
  simp only [Compatible,slots,capacity,freshFor]
  omega

theorem room : Room k (P.slots k d) := by
  constructor <;> simp only [slots,capacity] <;> omega

def scanner := marker (P.slots k d).arity

def tickets := (P.slots k d).auxiliary ⟨0, Nat.lt_trans (by decide) (P.room k d).wide⟩

def replies := (P.slots k d).auxiliary ⟨1, Nat.lt_trans (by decide) (P.room k d).wide⟩

theorem scanCode : (P.slots k d).code (P.scanner k d) = P.scan :=
  replaceMarker _

theorem ticketCode : (P.slots k d).code (P.tickets k d) = P.ticket :=
  replaceAuxiliary _ _

theorem replyCode : (P.slots k d).code (P.replies k d) = P.reply :=
  replaceAuxiliary _ _

theorem blocked (i : Fin (P.slots k d).arity) (xs : Fin 3 → Term m) :
    ¬ safeEq (P.slots k d).arity (.comp (.proj i) (blanks (P.slots k d).arity) xs) :=
  fun h => h ⟨rfl,rfl⟩
end Ports

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
