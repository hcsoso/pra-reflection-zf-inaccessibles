import TimeTravelZF.CertificateSessionMinimumRowsLaw
import TimeTravelZF.CertificateSessionMinimumObserved
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}

open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open History History.Generate History.Generate.Command
open Arithmetic.Certificate.Parameter.Slot (packedCost)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
set_option maxRecDepth 8000
open Inputs Inputs.Archive Inputs.Archive.Links
open Collect.Shared.Reentry
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy (padLabels)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming rows → seedRows
open Travel.Agreement Travel.Agreement.ProofTree.Depth.Ledger
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf
open Launch.BankSeed.Numerals.Batch.Supply renaming snapshot → boardView

open Collect.Shared (Output)

open Arithmetic.Certificate.FamilyCode renaming left → takeL, right → takeR
open CommandProof (pages message)

def minimumOutput (D : Session) (A : Aux.F) (a t : Term n) : Output n :=
  let g := packed D.fuel D.k a
  let N := (History.header g).budget
  let z := Collect.Shared.keyAt t
  let x := valueAt D.k N (branchArgument t) (branchProofs t) (branchFormula t)
  let c := returnedTree D.k N (branchArgument t) (branchProofs t) (branchFormula t)
  let w := Minimum.Reply.base (Annotation.frame (note z))
  let shelf := snd (snd (localData t))
  let trees := Service.Least.certificates A (note z) x c (savedXs z) (savedTrees shelf z)
  ⟨.unary .succ (clock t), fst (papers t), snd (papers t), fst (localData t), w, shelf,
    Minimum.goal A, Service.Least.replies x (savedXs z), trees⟩

def minimumPages (room : SeedRoom D.k slot) (A : Aux.F)
    (bound : Slot.formulaPeak (MinimumRows.law D.k A Term.var) < slot.arity)
    (state : Procedure slot Δ (D.waitingState a table t))
    (gate : Procedure slot Δ (Service.Least.Search.bodyMatches A
      (branchArgument t) (branchProofs t) (branchFormula t))) :
    Procedure slot Δ (pages D a table (D.minimumOutput A a t)) := by
  let g := packed D.fuel D.k a
  let v := reg D.k D.policy g (.unary .succ (clock t))
  let σ : Fin 4 → Term n := Fin.cases g (triple v table t)
  let r := D.minimumOutput A a t
  have start := reloadedItems (D := D) (a := a) (table := table) (t := t)
    room.wide state.conjRight.conjRight
  have items := ((MinimumRows.applyAt A bound σ).impElim start).impElim gate
  have cargo := waitCargo (D := D) (a := a) (table := table) (t := t) room state.conjLeft
  have old := state.conjLeft.conjLeft.conjLeft.conjLeft.conjLeft
  have book : Procedure slot Δ (D.outputBook a r) :=
    join room.wide old.conjLeft.conjRight.conjRight.conjRight.conjLeft old.conjRight.conjLeft
  exact loadOutput (D := D) (a := a) (table := table) (r := r) room.wide
    state.conjLeft.conjRight.conjLeft.conjLeft state.conjRight.conjLeft book cargo items

/-- The ordinary ready fields followed by both physical observations at the logical clock. -/
def observedReady (D : Session) (a table origin : Term n) (r : Output n) :=
  let load := pages D a table r
  let args := Service.Least.two r.target (Exit.neg r.target)
  let dst := Restart.now D.k D.policy (packed D.fuel D.k a) r.time
  Formula.conj (takeL load) (.conj (takeR (takeR load)) (.conj (Internal.lower dst.grade .one)
    (.conj (Travel.mem args (Exit.neg r.target)) (.conj (Travel.mem args r.target)
      (D.minimumObserved a r.time (message origin r))))))

def minimumReady (room : SeedRoom D.k slot) (ret : Guarded.Return.Room D.k slot) (A : Aux.F)
    (bound : Slot.formulaPeak (MinimumRows.law D.k A Term.var) < slot.arity)
    (state : Procedure slot Δ (D.waitingState a table t))
    (gate : Procedure slot Δ (Service.Least.Search.bodyMatches A
      (branchArgument t) (branchProofs t) (branchFormula t)))
    (obs : Procedure slot Δ (D.minimumObserved a (.unary .succ (clock t))
      (message (originAt t) (D.minimumOutput A a t)))) :
    Procedure slot Δ (D.observedReady a table (originAt t) (D.minimumOutput A a t)) := by
  let gt := room.wide
  let r := D.minimumOutput A a t
  have data := minimumPages (D := D) (a := a) (table := table) (t := t) room A bound state gate
  have row := state.conjLeft.conjRight.conjLeft
  have one := row.conjRight.conjRight.conjRight.conjRight.conjLeft
  have grade := Procedure.bound gt (.symm gt one) (.small gt (.refl _)) (Service.reflexive gt .one)
  have pair := (Guarded.Return.members (Δ := Δ) ret.memberBound r.target (Exit.neg r.target) .one).impElim
    (.small gt (.refl _))
  exact join gt data.conjLeft (join gt data.conjRight.conjRight
    (join gt grade (join gt pair.conjRight.conjRight (join gt pair.conjRight.conjLeft obs))))

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
