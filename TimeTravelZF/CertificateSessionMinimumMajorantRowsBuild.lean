import TimeTravelZF.CertificateSessionMinimumMajorantRowsPlan

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant.Lift
open Coding Aux.Replay.Numeric PRLogic PRA
variable {V : Type} {n : Nat}

open Program Stopping MinimumRebuildCode
open Aux.Replay.Numeric.Internal TreeScan.Travel.Agreement.ProofTree

theorem rebuildSmall {u : Aux.F → Aux.F} {v x c : Aux.F → Term n} (hu : Syntax u)
    (hv : Small v) (hx : Small x) (hc : Small c) :
    Small (fun A => NumericLift.rebuild (u A) (v A) (x A) (c A)) := by
  obtain ⟨f,hf⟩ := majorize build
  obtain ⟨g,hg⟩ := majorize MenuSub.applyList
  have ts : Below (fun A => term (template (u A))) := by
    apply (hu.apply f).congr
    intro A
    rw [← exactCode]
    exact hf _ _ (fun i => Fin.cases (Nat.le_refl _) (fun j => Fin.elim0 j) i)
  have args : Below (fun A => listCode term [v A,x A,c A]) :=
    hv.join (hx.join (hc.join (.constant 0)))
  apply ((ts.envelope args).apply g).congr
  intro A
  rw [← plug]
  exact hg _ _ (fun i => Fin.cases (Nat.le_max_left ..)
    (Fin.cases (Nat.le_max_right ..) (fun j => Fin.elim0 j)) i)

end TimeTravelZF.Arithmetic.Certificate.Majorant.Lift
