import TimeTravelZF.CertificateVariablePack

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

def block (fuel : Program 1) (scanner : Program 3) (a g : Term n) :=
  Formula.conj (journal (packedCost fuel) scanner a g) (filteredAt (original a) g)

def condition (fuel : Program 1) (scanner : Program 3) (z a : Term n) :=
  Formula.conj (entryValid (inspector (packedCost fuel) scanner) a z) (guardedBy z (original a))

def joint (fuel : Program 1) (scanner : Program 3) : Program 2 :=
  Inputs.Test.code (condition fuel scanner (.var 0) (.var 1))

def checked (fuel : Program 1) (scanner : Program 3) (a g : Term n) :=
  every (joint fuel scanner) g a

def jointLaw (gt : 3 < slot.arity) (fuel : Program 1) (scanner : Program 3) (z a : Term n) :
    Procedure slot Δ (relates (condition fuel scanner z a) (.binary (joint fuel scanner) z a)) := by
  have h := Arithmetic.Certificate.Parameter.Gates.reflect (Δ := Δ) gt (Fin.cases z (Fin.cases a Fin.elim0))
    (condition fuel scanner (.var (n := 2) 0) (.var 1))
    (Inputs.Test.plainOf (.conj (.eq _ _) (.imp (.eq _ _) (.imp (.eq _ _) (.eq _ _)))))
  simp only [condition,Inputs.Archive.Entries.valid,Frozen.original,guardedBy,addressOf,late,key,hd,frameOf,
    fst,snd,Internal.lower,mem,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
    Term.subst_one,numberSubst,Term.subst,Fin.cases_zero] at h
  exact h

def jointPoint (gt : 3 < slot.arity) (fuel : Program 1) (scanner : Program 3) (a : Term n) :
    Point slot (inspector (packedCost fuel) scanner) filterCode (joint fuel scanner) a (original a) a := by
  intro Γ v saved filter
  exact .impElim (jointLaw gt fuel scanner v a).conjLeft
    (join gt saved (.impElim (filterLaw gt v (original a)).conjRight filter))

def combined (room : SeedRoom k slot) (h : Procedure slot Δ (block fuel scanner a g)) :
    Procedure slot Δ (checked fuel scanner a g) := by
  have point : Point slot (inspector (packedCost fuel) scanner) filterCode (joint fuel scanner)
      (rise a) (Frozen.original (rise a)) (rise a) := jointPoint room.wide fuel scanner (rise a)
  have e : original (rise a) = rise (original a) := by
    simp only [Frozen.original,rise,fst,snd,Term.rename_unary]
  rw [e] at point
  exact combine room point h.conjLeft h.conjRight

end Variable
end Entries
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
