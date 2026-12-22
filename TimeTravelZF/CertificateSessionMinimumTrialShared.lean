import TimeTravelZF.CertificateSessionMinimumTrial
import TimeTravelZF.CertificateSessionMinimumShared

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Trial
open PRLogic
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.MinimumBody.Opaque (Codes)
variable (C : Codes) (x y p : Term 2) (S : Slot 2)

theorem shared : Shared (extend C x y p S) S where
  arity := rfl
  three i h := by
    match i with
    | 0 | 1 | 2 => rfl
    | i+3 => omega
  physical i lo hi := by
    obtain rfl | rfl : i = 7 ∨ i = 8 := by omega
    · rfl
    · rfl
  one i h := by
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | i+5 => omega

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Trial
