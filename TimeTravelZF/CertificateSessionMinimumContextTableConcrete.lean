import TimeTravelZF.CertificateSessionMinimumContextTableCertified
import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationSummary

set_option autoImplicit false

namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch.NumberSite
namespace DynamicSite.Callback.Concrete

open Inaccessible.Induction (language)
variable {k m : Nat}

def width (k : Nat) :=
  max (Fabric.Agree.Rule.Plan.capacity k)
    (max (Callback.budget k).width
      (max Fabric.Step.AuxFold.charge Fabric.Step.AuxFold.Runtime.limit))

theorem room (h : width k ≤ m) : Fabric.Agree.Rule.Plan.capacity k ≤ m :=
  (Nat.max_le.mp h).1

theorem wide (h : width k ≤ m) : 3 < m :=
  Nat.lt_trans (by decide : 3 < 4) (Fabric.Agree.Rule.Plan.large (room h))

theorem fits (h : width k ≤ m) : (Callback.budget k).width ≤ m :=
  (Nat.max_le.mp (Nat.max_le.mp h).2).1

theorem cost (h : width k ≤ m) : Fabric.Step.AuxFold.Cost m :=
  Fabric.Step.AuxFold.enough (Nat.max_le.mp (Nat.max_le.mp (Nat.max_le.mp h).2).2).1

theorem runtime (h : width k ≤ m) : Fabric.Step.AuxFold.Runtime.Budget m :=
  Fabric.Step.AuxFold.Runtime.budget (Nat.max_le.mp (Nat.max_le.mp (Nat.max_le.mp h).2).2).2

def site (h : width k ≤ m) := Fabric.Agree.Rule.Plan.site (room h) (language k)

def proof (h : width k ≤ m) : Certifies (site h) k m (language k) :=
  dynamicProof (room h) (language k)

def chosen (k : Nat) := site (k := k) (m := width k) (Nat.le_refl _)

def certified (k : Nat) : Certifies (chosen k) k (width k) (language k) :=
  proof (Nat.le_refl _)

theorem large (k : Nat) : 3 < width k := wide (k := k) (Nat.le_refl _)
theorem sufficient (k : Nat) : (Callback.budget k).width ≤ width k := fits (Nat.le_refl _)

end DynamicSite.Callback.Concrete
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch.NumberSite

