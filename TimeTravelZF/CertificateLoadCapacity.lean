import TimeTravelZF.CertificateCapacity
import TimeTravelZF.CertificatePolicyBootRows

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded

def loadCapacity (k : Nat) : Capacity (LoadRoom k) := by derive_capacity

end TimeTravelZF.Arithmetic.Certificate.Parameter