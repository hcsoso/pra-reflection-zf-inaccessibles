import TimeTravelZF.CertificateSessionHistoryStartCarry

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

def shape (d : Nat) (u sz b l r : Term n) :=
  Formula.eq (Read.subject u) (Stock.cellTerm sz (tagTerm d b) (Read.context u) l r)

def rawLaw (d : Nat) (u g v sz b l r : Term n) :=
  let q := Menu.originAt u
  Formula.imp (shape d u sz b l r)
    (.conj (WidthScan.atom d (Read.subject u))
      (.eq (.ternary Prepare.router g v (.unary Schedule.selectCode q)) q))

def rawProof (h : 8 ≤ d) (ne : d ≠ 18) (nc : d ≠ 19) (u g v sz b l r : Term n) :
    Proof [] (rawLaw d u g v sz b l r) := by
  let t := snd (snd u)
  have cell : Proof [shape d u sz b l r] (shape d u sz b l r) := assumeEq
  have op := Forward.opcode cell
  have sel := (Schedule.selectEq _ _ _ _ _ _ _ _).eqTrans (Forward.raw h
    (fst (Replay.headPair t)) (fst (Replay.data t)) (snd (Replay.inputs t))
    (fst (Replay.evidence t)) (fst (Replay.books t)) (snd (Replay.books t)) cell)
  exact .impIntro (.conjIntro op ((mapThree Prepare.router (.refl _) (.refl _) sel).eqTrans
    (Prepare.pass _ _ _ _ _ _ _ _ (WidthScan.other op ne) (WidthScan.other op nc))))

def rawSchema (d : Nat) : Formula 7 :=
  rawLaw d (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)

def rawAt (lt : Slot.formulaPeak (rawSchema d) < slot.arity)
    (h : 8 ≤ d) (ne : d ≠ 18) (nc : d ≠ 19) (u g v sz b l r : Term n) :
    Procedure slot Δ (rawLaw d u g v sz b l r) := by
  let σ : Fin 7 → Term n := Fin.cases u (Fin.cases g (Fin.cases v (Fin.cases sz (triple b l r))))
  have proof : Procedure slot Δ ((rawSchema d).subst σ) :=
    .fixed σ (rawProof h ne nc _ _ _ _ _ _ _) lt
  simp only [rawSchema,rawLaw,shape,Stock.cellTerm,tagTerm,Menu.originAt,queueBranch,taggedWord,Travel.pair,
    Read.subject,Read.context,Replay.data,Replay.headPair,Replay.inputs,Replay.books,Replay.evidence,
    WidthScan.atom,WidthScan.opcode,TreeScan.instr,TreeScan.fields,hd,fst,snd,
    Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,numberSubst,Term.subst] at proof
  exact proof

def registeredRaw (room : LoadRoom D.k slot) (lt : Slot.formulaPeak (rawSchema d) < slot.arity)
    (h : 8 ≤ d) (ne : d ≠ 18) (nc : d ≠ 19) (mode : route D selector rest back)
    (old : Procedure slot Δ (D.registeredAt a table u)) (cell : Procedure slot Δ (shape d u sz b l r)) :
    Procedure slot Δ (.conj (WidthScan.atom d (Read.subject u))
      (observed D a (fst u) (Menu.originAt u)
        (Regular.Initial.choose Regular.Initial.reset rest)
        (Regular.Initial.choose Regular.Initial.hold back))) := by
  let g := packed D.fuel D.k a
  let v := reg D.k D.policy g (fst u)
  have proof := (rawAt lt h ne nc u g v sz b l r).impElim cell
  have cmd := Procedure.chainEq room.wide old.conjRight.conjRight.conjRight proof.conjRight
  exact join room.wide proof.conjLeft (raw room mode _ cmd)


end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
