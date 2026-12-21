import TimeTravelZF.CertificateArchiveDecode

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
namespace Address

def comparison (a : S.Address slot) :
    S.fact (agreesAt (a.value 2) (Walk.var 1) (SourceProgram.value body)) := by
  have l := S.fields.compatible.cast (readBindings B.trial a.agrees body ClaimCode.shape)
  have m := S.fields.agreement.cast (readBindings B.trial a.agrees body ClaimCode.agrees)
  have v := a.valid.valid
  exact ⟨_,pairRow (S.inside.valid 0) (Pattern.formProof v ClaimCode.shape)
    (Pattern.formProof v ClaimCode.agrees) l.check m.check⟩

def start (a : S.Address slot) {k : Nat} {r : Fin 6 → Term 2} {u f x c : Term 2}
    (q : Copied localInputs (layer B) (S.inside.tail 0) k r u f x c (a.value 2)) :
    State localInputs (layer B) (S.inside.tail 0) k r u f x c (Walk.var 1) Recover.fresh
      (arity body) body :=
  ⟨q.start S.challenge.ctx S.challenge.frame a.comparison,S.challenge⟩

end Address
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode