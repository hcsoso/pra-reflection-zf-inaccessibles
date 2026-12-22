import TimeTravelZF.CertificateSessionMinimumBudgetFixed
import TimeTravelZF.CertificateSessionMinimumDeriveTables
import TimeTravelZF.CertificateSessionMinimumOpaqueRun
import TimeTravelZF.CertificateSessionMinimumTrialShared
import TimeTravelZF.CertificateSessionMinimumTailPorts

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared
open Program PRLogic
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded Dynamic Dynamic.Session
open MinimumBody.Opaque (Codes)
open MinimumBody.Opaque.Render.Context (canonical trial)
open MinimumBody.Opaque.Compile (x y p)
open MinimumFold.AmbientData.FramePack (readSlot)
open MinimumFold.AmbientData (decoder)
open Uniform.Fields (frameWidth)
open Uniform (Fields)
variable {m : Nat} (k : Nat) (a table t : Term m) (rest back : Program 3)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def screened {u v : Slot 2 → Program 1} (hu : Head u) (hv : Head v) :
    Head (fun S => Mode.Screen.site k (u S) (v S)) := by
  derive_shared

def controllerWidth :=
  (fixedBudget k a t table (constant Frozen.requestInit)
    (sendTable k (spareHead 1 (by decide)) (constant rest))
    (replyTable k (spareHead 1 (by decide)) (constant back))
    baseHead (screened k (singleHead 2 (by decide)) (singleHead 0 (by decide))) scanner).width

theorem controller (z : Fields) (P : Ports) (cmd : Program 2) (C : Codes)
    (fit : controllerWidth k a table t rest back ≤ (z.frame k P).arity)
    (gt : 7 < (z.frame k P).arity) :
    let d := (z.frame k P).arity
    let selector := (z.bind k P).replies k (frameWidth k)
    let D := z.screenedService k P (controllerSend k selector rest) (controllerReply k selector back) cmd
    (canonical d D a table t p).Fixed (MinimumBody.Opaque.Render.Context.trial C m d) := by
  let d := (z.frame k P).arity
  let R := MinimumBody.Opaque.Render.Context.trial C m d
  have h : Shared R (readSlot m d p) := Trial.shared C x y p _
  have ready := (fixedBudget k a t table (constant Frozen.requestInit)
    (sendTable k (spareHead 1 (by decide)) (constant rest))
    (replyTable k (spareHead 1 (by decide)) (constant back))
    baseHead (screened k (singleHead 2 (by decide)) (singleHead 0 (by decide))) scanner).fits
    h fit ((decoder m).slots p) (Mode.Screen.ordinary k (z.rawAt k P)) cmd
  have wide : 7 < R.arity := gt
  have b : 1 < R.arity := by omega
  have u : 2 < R.arity := by omega
  have v : 0 < R.arity := by omega
  simp only [spare,single,dite_eq_left b,dite_eq_left u,dite_eq_left v] at ready
  exact ready

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared
