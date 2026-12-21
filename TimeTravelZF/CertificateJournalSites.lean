import TimeTravelZF.CertificateJournalIdentity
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

open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded renaming anchors → seedPair
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming rootFor → rootData, combined → priorGate
open Reindex (emptyFrame compiledTable)

open TimeTravelZF.Inaccessible.Induction.Provenance (intact importRows)
open Arithmetic.Stopping
variable {m : Nat}

open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Journal renaming filed → registered, add → addRecord, nil → noRecords
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming file → fileRecord
variable {scanner : Program 3}

open TimeTravelZF.Inaccessible.Induction.NumericBridge
open TimeTravelZF.Inaccessible.Induction.Provenance (siteAt)
open Travel (slot)
open Cert.Vault.Special
open Target (savedPage)
variable {J : Formula n} {P B : Term n}


open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic (cargoAt)


namespace NumericalReply
open Tower (Site PairData)
open Tower.Runtime
open TimeTravelZF.Inaccessible.Induction
open Service.Least
open Cert.Vault.Special.Support.Check (which)
variable {G : Site n} {D : PairData n} {j w t g h s v : Term n}
set_option maxHeartbeats 1800000


open Arithmetic.Certificate.Parameter (Procedure ArithmeticRow Slot)
open Provenance.Restart.Cutoff.Guarded (SeedRoom join)
open Provenance.Restart.Cutoff.Guarded.Entries (extendLog)
open Provenance.Restart.Cutoff.Guarded.Entries.Variable (encodeEntry)
open Arithmetic.Certificate.Symbolic (journal inspector)
namespace Checked
variable {S : Arithmetic.Certificate.Parameter.Slot 2} {fuel : Program 1}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve
open Path.Retain
open Outer.Numeric Outer.Numeric.DownLeaf
open Arithmetic.Certificate.Parameter.Slot (formulaPeak)
variable {Γ : List (Formula 17)} {test : Program 1}

open Provenance.Restart.Cutoff.Guarded
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open Provenance.Frozen (addressOf signs late)
open Cert.Vault.Special.Mixed (selectLive selectZero)
open Mode.Screen (extraRow numericalRead onBranch)
open Provenance.Restart.Cutoff.Guarded.Entries (testEval)
variable {gate raw : Program 1}

def selection (x y z : Term n) :=
  Formula.imp (.eq x .zero) (.imp (nonzeroTerm y)
    (.eq (.ternary .ifZero x (.ternary .ifZero y .zero z) .one) z))

def choose (gt : 3 < S.arity) (x y z : Term n) :
    Procedure S Δ (selection x y z) := by
  let A : Formula 3 := selection (.var 0) (.var 1) (.var 2)
  have law : Proof [] A := .impIntro (.impIntro
    ((selectZero _ _ (.logical (.premise (.succ .zero)))).eqTrans
      (selectLive _ _ (.logical (.premise .zero)))))
  let σ : Fin 3 → Term n := Fin.cases x (Fin.cases y (Fin.cases z Fin.elim0))
  have width : formulaPeak A < 4 := by decide
  have h : Procedure S Δ (A.subst σ) := .fixed σ law (Nat.lt_of_lt_of_le width gt)
  simp only [A,selection,nonzeroTerm,Formula.neg,Formula.subst,Term.subst_ternary,
    Term.subst_zero,Term.subst_one,Term.subst] at h
  exact h

def inspect (gt : 3 < S.arity) (k : Nat) (raw gate : Program 1)
    (h : Procedure S Γ (special k)) :
    Procedure S Γ (.eq (.binary (oldTest (Mode.Screen.site k raw gate)) (item k) .zero)
      (.unary gate (item k))) := by
  let t := item k
  let p := Mode.Screen.site k raw gate
  have tail := ((choose (S := S) gt (addressOf t) (kind t)
    (.unary p t)).impElim h.conjRight.conjLeft).impElim h.conjRight.conjRight
  have selected := onBranch gt (numericalRead gt t) gate (Mode.Screen.ordinary k raw) h.conjLeft
  exact .chainEq gt (.small gt (testEval p t)) (.chainEq gt tail selected)

def siteLaw (k : Nat) (raw gate : Program 1) :=
  let p := Mode.Screen.site k raw gate
  Formula.imp (oldSites p (.var (n := 17) 6)) (.imp sign
    (.imp (.eq (.unary gate (item k)) .one) (oldSites p (next k))))

def updateSites (room : SeedRoom k S) (cap : formulaPeak (identify k) < S.arity)
    (raw gate : Program 1) : Procedure S [] (siteLaw k raw gate) := by
  let A := oldSites (Mode.Screen.site k raw gate) (.var (n := 17) 6)
  let B := Formula.eq (.unary gate (item k)) .one
  let Ξ := [B,sign,A]
  have law := Procedure.fixed (slot := S) (Γ := Ξ) Term.var (identityProof k) cap
  rw [Formula.subst_var] at law
  let e := inspect room.wide k raw gate (law.impElim (.logical (.premise (.succ .zero))))
  exact .impIntro (.impIntro (.impIntro (Provenance.Restart.Cutoff.Guarded.Entries.extendLog room _ _ _ _
    (.logical (.premise (.succ (.succ .zero)))) (.chainEq room.wide e (.logical (.premise .zero))))))

end Checked
end NumericalReply
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
