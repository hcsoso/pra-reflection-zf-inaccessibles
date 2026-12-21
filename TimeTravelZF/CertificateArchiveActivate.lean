import TimeTravelZF.CertificateArchiveExtract

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 320000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}

namespace Service
open Maximal (existsCode)
open Template (Ambient)
open Indexed (X W fetch scan)
open Lifting (ensure open2 open5 ltL ltR)
variable {d k : Term n} {trial : Bool}



open ClaimCode.Path.ArithmeticRead.Logic.Machine (truth)
open Compiler.Layout (localInputs)


namespace Site
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied
variable {B : Compiler.Layout} (S : Site B)


open ClaimCode.Operand.Closure (linked)
open ClaimCode.Operand.Closure.Archive
open ClaimCode.Operand.Compare (same smaller)
open TreeScan.Travel.Inputs.Archive.Links (sourceF)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)

variable {slot : Parameter.Slot 2} {S : Site B}


open ClaimCode.Operand.Closure.Archive.Descent (Copied State agreesAt)

open ClaimCode.Operand.Closure.Archive.Descent
open Inaccessible.Induction.Provenance.Frozen.Transit (copied copyLaw)
open Uniform.Fields (receiverAddress)
open Parameter (Slot)
open Template.Standard (Admissible)
variable {level : Nat} {σ : Pattern.Slots 2 29}


def Active (S : Site B) (level : Nat) (σ : Pattern.Slots 2 29) :=
  State localInputs (layer B) (S.inside.tail 0) level (region level σ)
    (Descent.field σ (copiedFrame level)) (Descent.field σ copiedBody)
    (Descent.field σ (copiedValue level)) (Descent.field σ (copiedTree level))
    (Walk.var 1) Recover.fresh (arity body) body

def Address.activate (a : S.Address slot)
    (cap : Slot.formulaPeak (copyLaw level) < slot.arity)
    (room : Slot.termPeak receiverAddress < slot.arity)
    (v : Admissible localInputs σ (layer B))
    (p : S.fact (slot.form σ (copied level)))
    (e : slot.expr (σ 0) receiverAddress = a.value 2) : Active S level σ := by
  have read := extract slot cap v.valid p
  have eq : Proof localInputs (.eq (Descent.field σ receiverAddress) (a.value 2)) := by
    rw [← e]
    exact slot.staticTerm _ _ room
  have link := a.comparison.cast (agreeMove _ _ eq.symmEq)
  exact ⟨read.start S.challenge.ctx S.challenge.frame link,S.challenge⟩

def Address.activatePlug {m : Nat} {τ : Pattern.Slots 2 m} (a : S.Address slot)
    (cap : Slot.formulaPeak (copyLaw level) < slot.arity)
    (room : Slot.termPeak receiverAddress < slot.arity)
    (v : Admissible localInputs τ (layer B)) (ρ : Fin 29 → Term m)
    (p : S.fact (slot.form τ ((copied level).subst ρ)))
    (e : slot.expr (τ 0) (receiverAddress.subst ρ) = a.value 2) :
    Active S level (slot.plug τ ρ) := by
  rw [← slot.plugForm] at p
  refine a.activate cap room (slot.plugOk a.good v ρ) p ?_
  rw [slot.plugTerm]
  exact e

end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode