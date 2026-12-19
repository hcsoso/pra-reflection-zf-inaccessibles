import TimeTravelZF.BoundaryTITransferCatalog
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing.Route.Unified.Extended
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
open TimeTravelZF.Inaccessible.Induction.Transfer.Index
open Travel.Funding (terminal)
variable {n k : Nat} {Δ : List (Formula n)} {other alternate fallback rest scanner : Program 3}
variable {init : Program 1} {a i table pc x log labels w shelf ctx xs cs next : Term n}

variable (requests₀ : List Lookup.Entry)

def send (k : Nat) (other rest : Program 3) :=
  Regular.Initial.send k other (Opcode.choose (Lookup.program request requests₀) rest)

def respond (k : Nat) (alternate fallback : Program 3) :=
  Regular.Initial.respond k alternate (Opcode.choose (Lookup.program (responseAt k) requests₀) fallback)

def execute {A : Aux.F} {t : Aux.Num} (member : (A,t) ∈ requests₀)
    (old : Proof Δ (live k init (emitAt k (send requests₀ k other rest)) (update k (respond requests₀ k alternate fallback))
      scanner a i table pc x log labels w shelf ctx xs cs next))
    (cell : Proof Δ (.eq x (terminal 26 (payload A t) ctx))) :
    Proof Δ (instructions k init (send requests₀ k other rest) (respond requests₀ k alternate fallback)
      A t a i log shelf w ctx xs cs (Decode.branch pc x w ctx xs cs log shelf)) := by
  have step := Controller.output (Opcode.queued old cell)
  refine Proof.conjIntro ((Proof.conjLeft step).eqTrans ?_) ((Proof.conjRight step).eqTrans ?_)
  · refine (Regular.Initial.emit3 k other _ _ _ _ _).eqTrans ?_
    refine (bypass _ _ _ _ _ pc w xs cs log shelf cell).eqTrans ?_
    refine (Opcode.select _ _ _ _ _ pc w xs cs log shelf cell).eqTrans ?_
    refine (Lookup.select request member _ _ _ pc w xs cs log shelf cell).eqTrans ?_
    exact Signal.requestEq t _ _ _ pc x w ctx xs cs log shelf
  · refine (Regular.Initial.reply3 k alternate _ _ _ _ _).eqTrans ?_
    refine (bypass _ _ _ _ _ pc w xs cs log shelf cell).eqTrans ?_
    refine (Opcode.select _ _ _ _ _ pc w xs cs log shelf cell).eqTrans ?_
    refine (Lookup.select (responseAt k) member _ _ _ pc w xs cs log shelf cell).eqTrans ?_
    exact Signal.read k A t _ _ _ _ pc x w ctx xs cs log shelf


end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing.Route.Unified.Extended
