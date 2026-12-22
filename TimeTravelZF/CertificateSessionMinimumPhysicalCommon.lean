import TimeTravelZF.CertificateSessionMinimumScreenCommon
import TimeTravelZF.CertificateSessionHistoryStartChannels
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
variable {m : Nat} (k : Nat) (a table t : Term m)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000


open PhysicalLaunch (send answer unpack)

def physicalHead (j : Nat) (lo : 6 ≤ j) (hi : j ≤ 7) : Head (single j) := by
  refine (size j).map ?_
  intro S T h wide
  unfold single
  rw [dite_eq_left wide]
  rw [markCode,unaryMark,code,recOutput,← h.arity,baseTag]
  exact congrArg RootCode.gate (h.physical (j+1) (by omega) (by omega))

def outbound {u : Slot 2 → Program 1} (hu : Head u) :
    Head (fun S => send (unpack (u S))) := by
  derive_shared

def inbound {u : Slot 2 → Program 1} (hu : Head u) :
    Head (fun S => answer k (unpack (u S))) := by
  derive_shared

def outgoing (d : Nat) (wide : 7 < d) := send (PhysicalLaunch.dispatch d wide)

def incoming (d : Nat) (wide : 7 < d) := answer k (PhysicalLaunch.continuation d wide)

def physicalWidth :=
  (fixedBudget k a t table (constant Frozen.requestInit)
    (sendTable k (spareHead 1 (by decide)) (outbound (physicalHead 6 (by decide) (by decide))))
    (replyTable k (spareHead 1 (by decide)) (inbound k (physicalHead 7 (by decide) (by decide))))
    baseHead (screened k (singleHead 2 (by decide)) (singleHead 0 (by decide))) scanner).width

theorem physicalController (z : Fields) (P : Ports) (cmd : Program 2) (C : Codes)
    (fit : physicalWidth k a table t ≤ (z.frame k P).arity)
    (gt : 7 < (z.frame k P).arity) :
    let d := (z.frame k P).arity
    let selector := (z.bind k P).replies k (frameWidth k)
    let D := z.screenedService k P (controllerSend k selector (outgoing d gt)) (controllerReply k selector (incoming k d gt)) cmd
    (canonical d D a table t p).Fixed (MinimumBody.Opaque.Render.Context.trial C m d) := by
  let d := (z.frame k P).arity
  let R := MinimumBody.Opaque.Render.Context.trial C m d
  have h : Shared R (readSlot m d p) := Trial.shared C x y p _
  have ready := (fixedBudget k a t table (constant Frozen.requestInit)
    (sendTable k (spareHead 1 (by decide)) (outbound (physicalHead 6 (by decide) (by decide))))
    (replyTable k (spareHead 1 (by decide)) (inbound k (physicalHead 7 (by decide) (by decide))))
    baseHead (screened k (singleHead 2 (by decide)) (singleHead 0 (by decide))) scanner).fits
    h fit ((decoder m).slots p) (Mode.Screen.ordinary k (z.rawAt k P)) cmd
  have wide : 7 < R.arity := gt
  have b : 1 < R.arity := by omega
  have u : 2 < R.arity := by omega
  have v : 0 < R.arity := by omega
  have six : 6 < R.arity := by omega
  simp only [dite_eq_left wide,dite_eq_left six,spare,single,dite_eq_left b,dite_eq_left u,dite_eq_left v] at ready
  exact ready

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared
