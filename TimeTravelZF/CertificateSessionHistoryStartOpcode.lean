import TimeTravelZF.CertificateSessionHistoryStartRaw

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 520000

namespace Session
variable {D : Session}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming tagged → taggedWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming switchAt → selectTag
namespace PhysicalLaunch
variable {d : Nat}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (roofTicket)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode renaming branch → queueBranch
open ScanTable.FixedLookup.NumberGate (fires combine evaluateGate off toGate quiet)
set_option maxRecDepth 8192
set_option pp.maxSteps 150


open History History.Generate History.Generate.Command
open Script.Scan TreeScan.Travel.Grid TreeScan.Travel.Agreement TreeScan.Travel.Agreement.ProofTree Stopping
open Inputs Inputs.Archive Inputs.Archive.Links
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected
variable {i g b l r sz : Term n} {selector rest back : Program 3}

def opLaw (d j : Nat) (u i v g y z : Term n) :=
  let w := Travel.pair v (Menu.originAt u)
  Formula.imp (WidthScan.atom d (Read.subject u))
    (.eq (.ternary .ifZero (.ternary (Forward.test j) i w g) y z) (if d = j then y else z))

def opProof (d j : Nat) (u i v g y z : Term n) : Proof [] (opLaw d j u i v g y z) := by
  let q := Menu.originAt u
  let σ := TreeScan.input i (Travel.pair v q) g
  let A := WidthScan.atom d (Read.subject u)
  have cell : Proof [A] A := assumeEq
  have computed := Inputs.Test.termEq (Δ := [A]) σ
    (Commute.delta (Prepare.instruction (snd (.var 1))) (.numeral j))
  simp only [Commute.delta,Prepare.instruction,WidthScan.opcode,TreeScan.instr,TreeScan.fields,hd,fst,snd,
    Term.subst_binary,Term.subst_unary,numberSubst,Term.subst] at computed
  have e := rightField (Proof.refl (Δ := [A]) (Travel.pair v q))
  have word := rightField (leftField (rightField e))
  have op := (mapOne .leftCode (mapOne .pred (mapOne .leftCode (mapOne .rightCode
      (mapOne .leftCode (mapOne .pred word)))))).eqTrans cell
  have start := mapThree .ifZero computed (.refl y) (.refl z)
  unfold opLaw
  split
  · rename_i h
    subst j
    exact .impIntro (start.eqTrans (Path.yes op _ _))
  · rename_i h
    exact .impIntro (start.eqTrans (Path.no (.impIntro (.impElim (Anchor.distinct d j h)
      ((PRA.under _ op.symmEq).eqTrans assumeEq))) _ _))

def opSchema (d j : Nat) : Formula 6 :=
  opLaw d j (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

def opcodeAt {j : Nat} (gt : 3 < slot.arity)
    (lt : Slot.formulaPeak (opSchema d j) < slot.arity)
    (cell : Procedure slot Δ (WidthScan.atom d (Read.subject u))) (yes no : Program 3) (i v g : Term n) :
    let w := Travel.pair v (Menu.originAt u)
    Procedure slot Δ (.eq (.ternary (Forward.choose j yes no) i w g)
      (if d = j then .ternary yes i w g else .ternary no i w g)) := by
  let w := Travel.pair v (Menu.originAt u)
  let args := triple i w g
  let y := Term.ternary yes i w g
  let z := Term.ternary no i w g
  let σ : Fin 6 → Term n := Fin.cases u (Fin.cases i (Fin.cases v (triple g y z)))
  have h : Procedure slot Δ ((opSchema d j).subst σ) :=
    .fixed σ (opProof d j _ _ _ _ _ _) lt
  have first : ArithmeticRow Δ (.eq (.ternary (Forward.choose j yes no) i w g)
      (.ternary .ifZero (.ternary (Forward.test j) i w g) y z)) :=
    .ternaryApp (σ := args) (p := Forward.test j) (u := yes) (v := no) .ifZero (.refl _) (.refl _) (.refl _)
  unfold opSchema opLaw at h
  by_cases e : d = j <;> simp only [e, ↓reduceIte] <;>
    simp only [e, ↓reduceIte,Menu.originAt,queueBranch,taggedWord,Travel.pair,
    Read.subject,Read.context,Replay.data,Replay.headPair,Replay.inputs,Replay.books,Replay.evidence,
    WidthScan.atom,WidthScan.opcode,TreeScan.instr,TreeScan.fields,hd,fst,snd,
    Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,numberSubst,Term.subst] at h cell <;>
    exact .chainEq gt (.small gt first) (h.impElim cell)

def skipOpcode {j : Nat} (gt : 3 < slot.arity)
    (lt : Slot.formulaPeak (opSchema d j) < slot.arity) (ne : d ≠ j)
    (cell : Procedure slot Δ (WidthScan.atom d (Read.subject u))) (yes no : Program 3) (i v g : Term n) :
    let w := Travel.pair v (Menu.originAt u)
    Procedure slot Δ (.eq (.ternary (Forward.choose j yes no) i w g) (.ternary no i w g)) := by
  have h := opcodeAt gt lt cell yes no i v g
  simp only [ne, ↓reduceIte] at h
  exact h

def takeOpcode (gt : 3 < slot.arity)
    (lt : Slot.formulaPeak (opSchema d d) < slot.arity)
    (cell : Procedure slot Δ (WidthScan.atom d (Read.subject u))) (yes no : Program 3) (i v g : Term n) :
    let w := Travel.pair v (Menu.originAt u)
    Procedure slot Δ (.eq (.ternary (Forward.choose d yes no) i w g) (.ternary yes i w g)) := by
  have h := opcodeAt gt lt cell yes no i v g
  simp only [↓reduceIte] at h
  exact h


end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
