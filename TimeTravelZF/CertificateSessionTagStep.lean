import TimeTravelZF.CertificateSessionTagUpdate

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate Launch.BankSeed.Numerals
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 900000

namespace TagRun
open Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
open TreeScan.Travel.Agreement.ProofTree.Depth
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller renaming strategy → taggedPolicy, saved → taggedSaved, run → taggedRun
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels renaming stepCode → labelStep, next → taggedNext, labelAt → tagAt
variable {init : Program 1} {emit decide : Program 3} {x y l u : Term n}

open BankTrace


def anchor (k : Nat) (labels pages board : Term n) :=
  Formula.conj (.conj (Travel.slot labels Launch.BankSeed.two Ledger.bank) (BankOnly.holds labels))
    (RowAnchor.state k labels pages board)

theorem anchorSub (σ : Fin n → Term m) (k : Nat) (l p b : Term n) :
    (anchor k l p b).subst σ = anchor k (l.subst σ) (p.subst σ) (b.subst σ) := by
  simp only [anchor,RowAnchor.substState,Travel.slot,Launch.BankSeed.two,Ledger.bank,tagTerm,
    BankOnly.holds,Inputs.passes,Inputs.bad,Travel.size,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.numeral]

theorem localSub (σ : Fin n → Term m) (k : Nat) (l r : Term n) :
    (localState k l r).subst σ = localState k (l.subst σ) (r.subst σ) := by
  unfold localState RowAnchor.atBoard
  simp only [RowAnchor.substState,Travel.slot,Launch.BankSeed.two,Ledger.bank,tagTerm,
    BankOnly.holds,Inputs.passes,Inputs.bad,Travel.size,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.numeral,Generate.decode,fst,snd]

theorem updateSub (σ : Fin n → Term m) (l r s z y : Term n) :
    (RowAnchor.updated l r s z y).subst σ =
      RowAnchor.updated (l.subst σ) (r.subst σ) (s.subst σ) (z.subst σ) (y.subst σ) := by
  simp only [RowAnchor.updated,RowAnchor.simple,Prefix.tags,Prefix.table,Labels.blanks,
    Labels.extend,padLabels,Travel.snoc,TreeScan.push,Labels.safeLabel,Script.Scan.tl,tagTerm,
    Term.numeral,Generate.decode,Travel.size,fst,snd,Term.subst_unary,Term.subst_binary,
    Term.subst_ternary,Term.subst_zero]

def schema (k : Nat) : Formula 7 :=
  updateLaw k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)

def instanceAt (bound : Slot.formulaPeak (schema k) < slot.arity)
    (x r z s l y u : Term n) : Procedure slot Δ (updateLaw k x r z s l y u) := by
  let f : Fin 7 → Term n := Fin.cases x (Fin.cases r (Fin.cases z (Fin.cases s (triple l y u))))
  have law : Procedure slot Δ ((schema k).subst f) :=
    .fixed f (updateProof k _ _ _ _ _ _ _) bound
  simp only [schema,updateLaw,Formula.subst,guardSub,localSub,updateSub,Term.subst_ternary,Term.subst] at law
  exact law

def atIndex (k : Nat) (init : Program 1) (emit decide : Program 3) (g i : Term n) :=
  localState k (tagTape k init emit decide g i) (reg k (taggedPolicy k init emit decide) g i)

def step (gt : 3 < slot.arity) (bound : Slot.formulaPeak (schema k) < slot.arity)
    (h : Procedure slot Δ (testAt k (taggedPolicy k init emit decide) g idx))
    (old : Procedure slot Δ (atIndex k init emit decide g idx)) :
    Procedure slot Δ (atIndex k init emit decide g (.unary .succ idx)) := by
  let pol := taggedPolicy k init emit decide
  have law := instanceAt (Δ := Δ) bound (fst g) (reg k pol g idx) (instruction k pol g idx)
    (reg k pol g (.unary .succ idx)) (tagTape k init emit decide g idx)
    (picked k init emit decide g idx) (tagTape k init emit decide g (.unary .succ idx))
  have out := (law.impElim (.small gt (stepRegister k pol g idx))).impElim h
  exact (out.impElim (.small gt (advanceTags k init emit decide g idx))).impElim old

end TagRun
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
