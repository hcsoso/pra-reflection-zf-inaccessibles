import TimeTravelZF.CertificateSessionPairModeRowsLaw
import TimeTravelZF.CertificateSessionPairModeFile
import TimeTravelZF.CertificateSessionCollectionBookKeep
import TimeTravelZF.CertificateSessionOutputLoad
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
open Replay Replay.SetReply Replay.SetReply.Ticket
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open TimeTravelZF.Aux.Replay.Numeric.Internal.TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Special.Support.Check.Scope (bodyOf)
open TimeTravelZF.Aux.Replay.Numeric.Internal.TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Special.Support.Check.Origin (insMatrix)
open Launch.BankSeed.Numerals

structure PairRightDataRoom (k : Nat) (slot : Slot 2) extends SeedRoom k slot where
  positive : Positive.Room k slot
  rows : Slot.formulaPeak (PairMode.rowsLaw k Term.var) < slot.arity
  carry : Slot.formulaPeak (PairModeFile.law k Term.var) < slot.arity
  filter : Slot.formulaPeak (Collect.CallbackWrite.keepLaw k Term.var) < slot.arity

def pairRightOutput (D : Session) (a t : Term n) : Output n :=
  let g := packed D.fuel D.k a
  let i := Term.unary .succ (clock t)
  let v := reg D.k D.policy g i
  let src := Generate.decode v
  let N := (History.header g).budget
  let z := Collect.Shared.keyAt t
  let x := valueAt D.k N (branchArgument t) (branchProofs t) (branchFormula t)
  let c := returnedTree D.k N (branchArgument t) (branchProofs t) (branchFormula t)
  let w := ProofTree.Context.resume (note z)
  let m := Ticket.pairProof D.k N src.log (debit src.board) (lhs x) (Facts.pt w .zero)
    (pair (lhs (rhs (rhs x))) (lhs (rhs (lhs c))))
  let y := Env.extended false w (lhs x)
  ⟨.unary .succ i, fst (papers t), newLabels (snd (papers t)), PairMode.tapeAt D.k g v t,
    y, snd (snd (localData t)), literalCode, Service.Least.two m (rhs (rhs (rhs x))),
    Service.Least.two (Depth.atom y literalCode m) (rhs (rhs (lhs c)))⟩

def rightReceipt (D : Session) (a t : Term n) :=
  let g := packed D.fuel D.k a
  let i := Term.unary .succ (clock t)
  let src := Restart.now D.k D.policy g i
  let N := (History.header g).budget
  let z := Collect.Shared.keyAt t
  let x := valueAt D.k N (branchArgument t) (branchProofs t) (branchFormula t)
  let c := returnedTree D.k N (branchArgument t) (branchProofs t) (branchFormula t)
  let w := ProofTree.Context.resume (note z)
  let F := bodyOf (Annotation.frame (note z))
  let b := Deduction.Permanent.Series.body D.k N src.log (debit src.board) .zero 1
  let d := lhs (rhs (lhs c))
  Seal.record (Travel.size (snoc (fst (localData t)) .zero))
    (Seal.payload (lhs x) (Facts.pt w .zero) (pair (lhs (rhs (rhs x))) d))
    (Seal.Records.body (Prefix.Check.body D.k b) (Env.extended false w (lhs x)) (insMatrix F) d)

def pairRightData (room : PairRightDataRoom D.k slot)
    (state : Procedure slot Δ (D.waitingState a table t))
    (matched : let g := packed D.fuel D.k a
               let v := reg D.k D.policy g (.unary .succ (clock t))
               Procedure slot Δ (PairMode.result true D.k g v t))
    (moved : Procedure slot Δ (D.pairRightStep a t)) :
    let r := D.pairRightOutput a t
    Procedure slot Δ (.conj (D.outputBook a r) (.conj (D.outputCargo a table r) (D.outputItems a table r))) := by
  let gt := room.wide
  let g := packed D.fuel D.k a
  let i := Term.unary .succ (clock t)
  let v := reg D.k D.policy g i
  let s := reg D.k D.policy g (.unary .succ i)
  let N := (History.header g).budget
  let labels := snd (papers t)
  let tape := fst (localData t)
  let log := fst (papers t)
  let shelf := snd (snd (localData t))
  let u := Collect.firstPage D.k N (Generate.decode v)
  let σ : Fin 10 → Term n := Fin.cases g (Fin.cases v (Fin.cases s
    (Fin.cases table (Fin.cases labels (Fin.cases tape (Fin.cases log (triple shelf u (D.rightReceipt a t))))))))
  let τ : Fin 6 → Term n := Fin.cases N (Fin.cases v (Fin.cases s (triple labels log .zero)))
  let ρ : Fin 5 → Term n := Fin.cases g (Fin.cases v (triple s table t))
  have old := waitCargo (D := D) (a := a) (table := table) (t := t) room.toSeedRoom state.conjLeft
  have past := state.conjLeft.conjLeft.conjLeft.conjLeft.conjLeft
  have book := join gt past.conjLeft.conjRight.conjRight.conjRight.conjLeft past.conjRight.conjLeft
  have start := state.conjLeft.conjRight.conjLeft
  have safe := start.conjRight.conjLeft
  have pos := (Positive.reached (Δ := Δ) room.positive D.policy
    (.unary (packedCost D.fuel) a) a i).impElim start.conjLeft
  have items := reloadedItems (D := D) (a := a) (table := table) (t := t)
    gt state.conjRight.conjRight
  have step := moved.conjRight.conjRight.conjRight
  have rows := ((PairMode.rowsAt (Δ := Δ) room.rows ρ).impElim matched).impElim items
  have ready := ((rows.impElim old.conjRight.conjRight).impElim safe).impElim pos
  have result := (ready.impElim step.conjLeft).impElim step.conjRight.conjLeft
  have rest := ((Collect.CallbackWrite.keepAt (Δ := Δ) room.filter τ).impElim step.conjLeft).impElim
    old.conjRight.conjLeft.conjLeft
  have file := old.conjLeft
  have saved := file.conjLeft
  have data := join gt saved.conjLeft (join gt saved.conjRight.conjLeft old.conjRight.conjLeft.conjRight)
  have input := join gt data file.conjRight.conjRight.conjLeft
  have rule := (PairModeFile.applyAt (Δ := Δ) room.carry σ).impElim safe
  have out := ((rule.impElim step.conjLeft).impElim state.conjRight.conjLeft.conjRight).impElim input
  have next := out.conjLeft
  have stored := join gt next.conjLeft (join gt next.conjRight.conjLeft saved.conjRight.conjRight)
  have checks := join gt out.conjRight file.conjRight.conjRight.conjRight
  have after := join gt stored (join gt file.conjRight.conjLeft checks)
  have cargo := join gt after (join gt (join gt rest next.conjRight.conjRight) result.conjLeft)
  exact join gt book (join gt cargo result.conjRight)

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
