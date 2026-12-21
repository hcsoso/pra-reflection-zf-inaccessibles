import TimeTravelZF.CertificateRouteTrip

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}

namespace Service
open Maximal (existsCode)
open Template (Ambient)
open TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
open Lifting (ensure open2 open5 ltL ltR)
variable {d k : Term n} {trial : Bool}

open Template.Standard (Fits Admissible)
open Pattern (Slots index)
open Walk (shiftVar substVar raised)
open Parameter (Slot Procedure ArithmeticRow InductionRow)




open Walk (var raisedNext raisedZero)


open Compiler.Layout (localInputs)
open Inaccessible.Induction


open Inaccessible.Induction.Provenance.Frozen

namespace Site
variable {B : Compiler.Layout} {S : Site B} {s : Slot 2}


namespace Trip
variable {k : Nat} (p : S.Paid s) {σ : Slots 2 26}

def patch (σ : Slots 2 26) : Slots 2 26 := fun d i =>
  if i = 23 then keyValues p.address.value d 1
  else if i = 24 then values p.address.value body d 2
  else if i = 25 then values p.address.value body d 1
  else σ d i

def patchOk (v : Admissible localInputs σ (layer B)) :
    Admissible localInputs (patch p σ) (layer B) := by
  constructor
  · intro d i
    unfold patch
    split
    · exact p.address.keyValid.valid d 1
    split
    · exact p.address.valid.valid d 2
    split
    · exact p.address.valid.valid d 1
    · exact v.valid d i
  · constructor
    · intro d j le i
      unfold patch
      split
      · exact p.address.keyValid.stable.shift d j le 1
      split
      · exact p.address.valid.stable.shift d j le 2
      split
      · exact p.address.valid.stable.shift d j le 1
      · exact v.stable.shift d j le i
    · intro d j le i t
      unfold patch
      split
      · exact p.address.keyValid.stable.subst d j le 1 t
      split
      · exact p.address.valid.stable.subst d j le 2 t
      split
      · exact p.address.valid.stable.subst d j le 1 t
      · exact v.stable.subst d j le i t

open TreeScan.Travel (fst snd pair)
open TreeScan.Travel.Inputs
open TreeScan.Travel.Inputs.Archive
open TreeScan.Travel.Inputs.Archive.Links (Cert.pointer Cert.details)

theorem subAddress {m l : Nat} (f : Fin m → Term l) (u : Term m) :
    (Provenance.address u).subst f = Provenance.address (u.subst f) := by
  simp only [Provenance.address,Links.Cert.pointer,Links.Cert.details,Script.Scan.hd,Track.Batch.noteAt,
    Track.Batch.refAt,Links.target,Links.number,Links.sourceF,Links.context,Links.notes,
    Links.children,Links.fixedPart,Links.site,Links.record,Ledger.entry,Annotation.origin,
    Annotation.pivot,Annotation.counter,Annotation.left,Annotation.frame,Annotation.page,
    Annotation.deps,fst,snd,TreeScan.Travel.pair,Term.subst_binary,Term.subst_unary]

def assemble (v : Admissible localInputs σ (layer B))
    (pre : S.fact (s.form (patch p σ) (Transit.before k)))
    (tree : ∀ d, s.expr (σ d) (Provenance.address Transit.tree) = p.address.value (2+d)) :
    Trip p k where
  slots := patch p σ
  valid := patchOk p v
  before := pre
  atTree d := by
    let link := fun _ : Fin 1 => Transit.tree
    let A := Provenance.address (.var (n := 1) 0)
    have eq : A.subst link = Provenance.address Transit.tree := by
      exact subAddress link (.var 0)
    have a := s.plugTerm (fun _ => patch p σ d) link A
    have b := s.plugTerm (fun _ => σ d) link A
    rw [eq] at a b
    exact a.symm.trans (b.trans (tree d))
  atTail _ := rfl
  atQuote _ := rfl
  atWitness _ := rfl

end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode