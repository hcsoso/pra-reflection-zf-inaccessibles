import TimeTravelZF.CertificateSessionMinimumPackFrame
import TimeTravelZF.CertificateSessionMinimumSeeded
import TimeTravelZF.CertificateSessionMinimumScreenCommon
import TimeTravelZF.CertificateSessionGeneratedLaunch

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.Searches
open Program PRLogic PRA Scan Assembly Parameter
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded Dynamic Dynamic.Session
open MinimumBody.Opaque (Codes Tail)
open MinimumBody.Opaque.Render (Context)
open MinimumFold.AmbientData.FramePack (decode)
open Pattern (Slots)
open Template (HistoryRow Ambient)
open Template.Standard (Admissible)
open Slot (Ports)
set_option maxHeartbeats 750000
set_option maxRecDepth 6000

variable {m : Nat} (z : Fields) (k : Nat) (P : Ports)
variable (D : Session) (a table t : Term m) (C : Codes)
variable (L : HistoryInduction.Language) (R : Program 2) (F : MinimumFold.Pack.Data m) (raw : Term 2)
variable {w g : Term 2} {σ : Slots 2 m}

def chosen (d : Nat) (D : Session) (a table t : Term m) (C : Codes)
    (L : HistoryInduction.Language) (R : Program 2) (k : Nat)
    (F : MinimumFold.Pack.Data m) (raw : Term 2) :=
  MinimumFold.Candidate.selected
    (MinimumFold.Candidate.check (Context.program d D a table t (C.seeded m) L) R)
    (MinimumFold.Pack.program k C F) raw MinimumFold.Pack.input

theorem layout (empty : ∀ j, P.unary (j+6) = .zero) :
    MinimumFold.AmbientData.FramePack.Layout (z.frame k P) where
  repeatLast _ := rfl
  unused i h := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm]
    exact empty j

def catalogue
    (wide : 7 < (z.frame k P).arity)
    (lt : Slot.peak GateCode.fallback < (z.frame k P).arity)
    (common : (Context.canonical (z.frame k P).arity D a table t MinimumBody.Opaque.Compile.p).Fixed
      (Context.trial (C.seeded m) m (z.frame k P).arity))
    (empty : ∀ j, P.unary (j+6) = .zero)
    (ok : (z.frame k P).Good hypotheses)
    (v : Admissible hypotheses σ w) (G : Ambient hypotheses w)
    (test : z.test = ordinaryCode k P)
    (h : Installed k P (data C (chosen (z.frame k P).arity D a table t C L R k F raw)
      (MinimumFold.Pack.fuel k)))
    (read : MinimumFold.Pack.Provides hypotheses
      (chosen (z.frame k P).arity D a table t C L R k F raw) F P w (G.tail 0) σ) :
    HistoryRow L hypotheses w (G.tail 0)
      ((z.frame k P).form σ (MinimumBody.claim D a table t
        (markers z k P (Nat.lt_trans (by decide : 3 < 7) wide)).view)) := by
  have eq := MinimumFold.Pack.equation h test read
  have proof := decode (layout z k P empty) ok v (G.valid 0) eq
  have prior := Codes.seededTail eq (marked z h (Nat.lt_trans (by decide : 3 < 7) wide))
  exact Context.run D a table t (C.seeded m) L R (MinimumFold.Pack.program k C F)
    raw MinimumFold.Pack.input wide lt common proof prior

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.Searches
