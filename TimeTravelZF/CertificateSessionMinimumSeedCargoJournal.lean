import TimeTravelZF.CertificateSessionMinimumSeedCargoRecords
import TimeTravelZF.CertificateJournalInsert
import TimeTravelZF.CertificateLoadCapacity
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Travel TreeScan.Travel.Grid TreeScan.Travel.Agreement
open ProofTree ProofTree.Depth Ledger Inputs Inputs.Archive Inputs.Archive.Links
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Travel (snoc)
open TimeTravelZF.Inaccessible.Induction.Transfer
variable {n k : Nat} {Δ : List (Formula n)}
variable {N table p b log labels tape y f x c ctx xs cs z u l a d shelf : Term n}

open TimeTravelZF.Inaccessible.Induction (NumericBridge.Position)
open TimeTravelZF.Inaccessible.Induction.NumericBridge (Tower.price)
open Travel.Funding (required)
open ObjectWalk (DiagonalRead.accepts)
variable {T : Signed.Formula} {ts : List (Term n)}


open History.Generate History.Generate.Command.Launch
open Reindex (emptyFrame compiledTable)
namespace BaseProof

open Arithmetic.Certificate.Uniform.Fields
open TimeTravelZF.Inaccessible.Induction.NumericBridge

open TimeTravelZF.Inaccessible.Induction
open Arithmetic.Certificate.Parameter (Procedure ArithmeticRow Slot)
open Provenance.Restart.Cutoff.Guarded (SeedRoom join)
open Provenance.Restart.Cutoff.Guarded.Entries.Variable (encodeEntry)
open Arithmetic.Certificate.Symbolic (journal inspector)
variable {S : Slot 2} {fuel : Program 1} {scanner : Program 3}

def emptyInitial (room : SeedRoom k S) (m : Nat) (N x z u t d y : Term n) :
    Procedure S Δ (.eq (Annotation.left (stamp m k N x z u t d y)) .zero) := by
  have l := room.fields
  let s := stamp m k N x z u t d y
  have h : Procedure S Δ (.eq s s) := .small room.wide (.refl s)
  have back := Procedure.second l (.second l (.second l (.second l h)))
  exact .first l (.second l (.second l (.second l (.second l back))))

def journalWrite (room : SeedRoom k S) (m : Nat) (N x z u t d y f : Term n)
    (old : Procedure S Δ (journal fuel scanner a log)) :
    Procedure S Δ (journal fuel scanner a (logged m k N x z u t d log y f)) := by
  let s := stamp m k N x z u t d y
  let r := reference log f .zero .zero .zero
  refine Provenance.Restart.Cutoff.Guarded.Entries.extendLog room _ _ _ _ old (encodeEntry room a s r ?_)
  refine .impIntro ?_
  let Γ := Script.Scan.nonzeroTerm (Annotation.left s) :: Δ
  have h : Procedure S Γ .falsum :=
    .impElim (.logical (.premise .zero)) (emptyInitial room m N x z u t d y)
  exact .impElim (.small room.wide (.impIntro (.absurd (.logical (.premise .zero))))) h

open Provenance.Restart.Cutoff.Guarded (emptyPass)

def emptyJournal (room : SeedRoom k S) (fuel : Program 1) (scanner : Program 3) (a : Term n) :
    Procedure S Δ (journal fuel scanner a .zero) := by
  let gt := room.wide
  have closed : Proof (n := 0) [] (.eq (size .zero) .zero) := sizeNil
  have limit : Slot.formulaPeak (.eq (size (Term.zero (n := 0))) .zero) ≤ 3 := by decide
  have sz := Procedure.fixed (Γ := Δ) Fin.elim0 closed (Nat.lt_of_le_of_lt limit gt)
  simp only [size, Formula.subst, Term.subst_unary, Term.subst_zero] at sz
  exact .chainEq gt (.binary gt _ sz (.small gt (.refl _))) (.small gt (emptyPass _ _))

def journalAll (j h : Nat) (room : SeedRoom (j+1) S) (fuel : Program 1)
    (scanner : Program 3) (c a : Term n) :
    Procedure S Δ (journal fuel scanner a (Journal.book j (Launch.root (j+1) c a) h)) := by
  match h with
  | 0 => exact emptyJournal room _ _ _
  | i + 1 =>
    have step : Procedure S Δ _ := journalAll j i room fuel scanner c a
    let g := Launch.root (j+1) c a
    let put (r : Request) (b : Term n) (old : Procedure S Δ (journal fuel scanner a b)) :
        Procedure S Δ (journal fuel scanner a (Journal.put j i r g b)) :=
      journalWrite room (r.index + 1) (header g).budget (keyAtRoot (j+1) g) (marker (j+1) g)
        (priorBoard (j+1) g) (tickAt (j+1) g 2) (tickAt (j+1) g 3)
        (Journal.slotFrame j i) (ClosedUse.form r.body) old
    exact put .collection _ (put .roofs _ step)
termination_by structural h

def journalBase (room : SeedRoom k S) (fuel : Program 1) (scanner : Program 3) (c a : Term n) :
    Procedure S Δ (journal fuel scanner a (SeedInput.prior k (Launch.root k c a)).log) := by
  cases k with
  | zero => exact emptyJournal room _ _ _
  | succ j =>
    let g := Launch.root (j+1) c a
    change Procedure S Δ (journal fuel scanner a (Loaded.read g (Journal.plan j).log))
    rw [Journal.logEq]
    exact journalAll j _ room _ _ _ _

def journalRoot (room : SeedRoom k S) (fuel : Program 1) (scanner : Program 3) :
    Procedure S [] (journal fuel scanner (.var 1) (LaunchBase.baseVector k 10)) := by
  let g := Launch.root k (.var (n := 4) 2) (.var 1)
  exact journalWrite room 11 (header g).budget (keyAtRoot k g) (marker k g) (priorBoard k g)
    (tickAt k g 2) (tickAt k g 3) emptyFrame (.var 0) (journalBase room fuel scanner (.var 2) (.var 1))

end BaseProof
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
