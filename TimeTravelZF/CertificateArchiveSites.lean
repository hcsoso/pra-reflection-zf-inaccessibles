import TimeTravelZF.CertificateArchiveActivate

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


open Pattern (Slots replace)
open Trip (twice)
variable {m : Nat} {τ : Slots 2 m}

def activateDirect (S : Site B) (s : Slot 2) (ok : s.Good Uniform.hypotheses)
    (τ : Slots 2 29) (v : Admissible localInputs (replace ρ τ) (W B))
    (eq : B.argument = s.expr (τ 0) receiverAddress)
    (cap : Slot.formulaPeak (copyLaw level) < (relocate s).arity)
    (room : Slot.termPeak receiverAddress < (relocate s).arity)
    (p : S.fact ((relocate s).form (twice (replace ρ τ)) (copied level))) :
    Active S level (twice (replace ρ τ)) :=
  (S.atTerm s ok τ v receiverAddress eq).activate cap room (Trip.twiceOk v) p rfl

def activateTrial (S : Site B) (s : Slot 2) (ok : s.Good Uniform.hypotheses)
    (τ : Slots 2 m) (v : Admissible localInputs (replace ρ τ) (W B))
    (t : Term m) (eq : B.argument = s.expr (τ 0) t)
    (cap : Slot.formulaPeak (copyLaw level) < (relocate s).arity)
    (room : Slot.termPeak receiverAddress < (relocate s).arity)
    (j : Fin 29 → Term m) (e : receiverAddress.subst j = t)
    (p : S.fact ((relocate s).form (twice (replace ρ τ)) ((copied level).subst j))) :
    Active S level ((relocate s).plug (twice (replace ρ τ)) j) := by
  refine (S.atTerm s ok τ v t eq).activatePlug cap room (Trip.twiceOk v) j p ?_
  rw [e]
  rfl

end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode