import TimeTravelZF.CertificateSessionMinimumRetainRun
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


def accepted :=
  let scheme := Context.program (z.frame k P).arity D a table t (C.seeded m) L
  MinimumFold.Filter.good MinimumFold.Candidate.base (MinimumFold.Candidate.check scheme R) raw
    (MinimumFold.Candidate.parameter (MinimumFold.Pack.program k C F) raw MinimumFold.Pack.input)

def catalogueAccepted
    (valid : Proof hypotheses (accepted z k P D a table t C L R F raw))
    (wide : 7 < (z.frame k P).arity)
    (lt : Slot.peak GateCode.fallback < (z.frame k P).arity)
    (common : (Context.canonical (z.frame k P).arity D a table t MinimumBody.Opaque.Compile.p).Fixed
      (Context.trial (C.seeded m) m (z.frame k P).arity))
    (empty : ∀ j, P.unary (j+6) = .zero)
    (ok : (z.frame k P).Good hypotheses)
    (v : Admissible hypotheses σ w) (G : Ambient hypotheses w)
    (test : z.test = ordinaryCode k P)
    (h : Installed k P (data C raw
      (MinimumFold.Pack.fuel k)))
    (read : MinimumFold.Pack.Provides hypotheses
      raw F P w (G.tail 0) σ) :
    HistoryRow L hypotheses w (G.tail 0)
      ((z.frame k P).form σ (MinimumBody.claim D a table t
        (markers z k P (Nat.lt_trans (by decide : 3 < 7) wide)).view)) := by
  have eq := MinimumFold.Pack.equation h test read
  have proof := decode (layout z k P empty) ok v (G.valid 0) eq
  have prior := Codes.seededTail eq (marked z h (Nat.lt_trans (by decide : 3 < 7) wide))
  exact Context.runAccepted D a table t (C.seeded m) L R (MinimumFold.Pack.program k C F)
    raw MinimumFold.Pack.input valid wide lt common proof prior

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.Searches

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


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open Pattern (extend)
open Template.Standard (Populated)
open Dynamic.Session.CommandProof (minimumLaw)
open Inaccessible.Induction (language)
variable {m : Nat} (z : Fields) (k : Nat) (P : Ports)
variable (rest back : Program 3) (cmd : Program 2)
variable (C : Codes) (R : Program 2) (F : MinimumFold.Pack.Data (m+3)) (raw : Term 2)
variable {w : Term 2} {σ : Slots 2 m}

def closeAccepted
    (valid : Proof hypotheses (accepted z k P (process z k P rest back cmd)
      (.var (n := m+3) (Fin.succ (Fin.succ 0))) (.var (Fin.succ 0)) (.var 0)
      C (language k) R F raw))
    (wide : 7 < (z.frame k P).arity)
    (lt : Slot.peak GateCode.fallback < (z.frame k P).arity)
    (fit : Slot.Shared.physicalWidth k (.var (n := m+3) (Fin.succ (Fin.succ 0)))
      (.var (Fin.succ 0)) (.var 0) ≤ (z.frame k P).arity)
    (er : rest = Slot.Shared.outgoing (z.frame k P).arity wide)
    (eb : back = Slot.Shared.incoming k (z.frame k P).arity wide)
    (room : BranchRoom k (z.frame k P))
    (bound : Slot.formulaPeak (MinimumRoute.law Mode.baseline k Term.var) < (z.frame k P).arity)
    (sr : ScreenRoom k (z.frame k P))
    (empty : ∀ j, P.unary (j+6) = .zero)
    (ok : (z.frame k P).Good hypotheses)
    (v : Admissible hypotheses σ w) (G : Ambient hypotheses w) (pop : Populated G)
    (test : z.test = ordinaryCode k P)
    (h : Installed k P (data C raw
      (MinimumFold.Pack.fuel k)))
    (read : MinimumFold.Pack.Provides hypotheses
      raw F P (.unary .succ (.unary .succ (.unary .succ w)))
      (G.up.up.up.tail 0) (extend (extend (extend σ)))) :
    HistoryRow (language k) hypotheses w (G.tail 0)
      ((z.frame k P).form σ (minimumLaw (process z k P rest back cmd)
        (MinimumBody.Legacy.binary ((z.bind k P).tickets k (frameWidth k))) m)) := by
  let a := Term.var (n := m+3) (Fin.succ (Fin.succ 0))
  let b := Term.var (n := m+3) (Fin.succ 0)
  let t := Term.var (n := m+3) 0
  let D := process z k P rest back cmd
  let s := (markers z k P sr.wide).view
  have common := Slot.Shared.physicalController k a b t z P cmd (C.seeded (m+3)) fit wide
  dsimp only at common
  rw [← er,← eb] at common
  have row := catalogueAccepted z k P D a b t C (language k) R F raw valid wide lt common empty ok
    v.up.up.up G.up.up.up test h read
  have routes := MinimumBody.controllerRoutes (D := D) s rest back rfl rfl
  exact MinimumBody.closeHistory (D := D) room bound s routes ok v G pop (agreement z h ok sr) row

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.Searches
