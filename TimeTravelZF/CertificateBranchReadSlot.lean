import TimeTravelZF.CertificateSessionReloadTrial

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000

namespace Entries
open Inputs.Archive.Entries renaming valid → entryValid, step → entryStep, allAt → every
open Arithmetic.Certificate.Parameter.Gates (choose branchCheck tests)
variable {q r₀ t : Program 2} {x y i : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open Script.Scan TreeScan.Library Inputs Inputs.Archive.Links
open Inaccessible.Induction.Transfer.Funded (Model)
open Frozen (guardedBy addressOf late original filterCode filteredAt requirement)
open Arithmetic.Certificate.Parameter.Gates (reflect relates)
variable {M : Model} {scanner : Program 3}
open Frozen (sourceArgs)
variable {p : Term n}

namespace Variable
open Arithmetic.Certificate.Symbolic (source inspector journal)
open Arithmetic.Certificate.Parameter.Slot (packedCost)
open TreeScan.Travel.Agreement
open TreeScan.Travel.Funding (demand)
variable {fuel other : Program 1}


def getAt (gt : 3 < slot.arity) (g i x : Term n)
    (hit : Procedure slot Δ (Travel.slot g i x)) :
    Procedure slot Δ (.eq (readAt g i) x) := by
  let args : Fin 2 → Term n := Fin.cases g (Fin.cases i Fin.elim0)
  have e : ArithmeticRow Δ (.eq (readAt g i) (.unary .pred (.binary Lists.lookup g i))) :=
    .unaryApp .pred (ArithmeticRow.refl (.app Lists.lookup args))
  have step : ArithmeticRow Δ (.eq (.unary .pred (.unary .succ x)) x) :=
    .eqTrans ⟨.equation (.recSucc (.zero 0) (.proj 0) Fin.elim0 x),fun _ _ => trivial⟩
      (.project _ 0)
  exact .chainEq gt (.small gt e) (.chainEq gt (.unary gt .pred hit) (.small gt step))

def readSlot (room : SeedRoom k slot) (q : Program 2) (g p i x : Term n)
    (all : Procedure slot Δ (every q g p))
    (range : Procedure slot Δ (Inputs.inRange g i))
    (hit : Procedure slot Δ (Travel.slot g i x)) :
    Procedure slot Δ (entryValid q p x) := by
  have gt := room.wide
  let u := Travel.pair g p
  let j := Term.unary .succ i
  have short := Arithmetic.Certificate.Parameter.Gates.truncate (Δ := Δ) gt (entryStep q)
    j u (.binary .sub (Travel.size g) j)
  have prev := previous room q g p i (short.impElim
    (.chainEq gt (.binary gt (Inputs.check (entryStep q)) range (.small gt (.refl u))) all))
  exact .chainEq gt (.binary gt q (.symm gt (getAt gt g i x hit)) (.small gt (.refl p))) prev

def decodeEntry (room : SeedRoom k slot) (p t r : Term n)
    (h : Procedure slot Δ (entryValid (inspector fuel scanner) p (Inputs.Archive.Links.target t r))) :
    Procedure slot Δ (Arithmetic.Certificate.Symbolic.source fuel scanner p (Annotation.origin t) (sourceF r)
      (Annotation.left t) (Annotation.frame t) (Inputs.Archive.Links.context r)) := by
  let z := Inputs.Archive.Links.target t r
  let σ := sourceArgs p z
  let τ := TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.args
    p (Annotation.origin t) (sourceF r) (Annotation.left t) (Annotation.frame t) (Inputs.Archive.Links.context r)
  have gt := room.wide
  have old : Procedure slot Δ ((schema fuel scanner).subst σ) := by
    rw [instantiate]
    exact (entry gt fuel scanner p z).conjRight.impElim
      (.chainEq gt (.small gt (evaluate _ _ _).symmEq) h)
  have l := room.fields
  have eq : Procedure slot Δ (.eq z (Inputs.Archive.Links.target t r)) := .small gt (.refl z)
  have rest := Procedure.second l eq
  have row := Procedure.second l rest
  have site := Procedure.first l row
  have body := Procedure.second l (.second l (.second l site))
  have ent := Procedure.first l (.second l row)
  have args : ∀ i, Procedure slot Δ (.eq (σ i) (τ i)) :=
    Procedure.consEq (.small gt (.refl p)) (Procedure.consEq (.first l site)
      (Procedure.consEq (.first l rest) (Procedure.consEq (.first l body)
        (Procedure.consEq (.second l body) (Procedure.consEq (.first l (.second l ent))
          (fun j => Fin.elim0 j))))))
  have result := Procedure.transport _ gt args old
  rw [instantiate] at result
  exact result

end Variable
end Entries
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
