import TimeTravelZF.CertificatePolicyCombine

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
open TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog renaming free → packedFree, inst → packedInst, holds → packedHolds, rule → packedRule, schema → packedSchema, inspect → packedInspect
open Script.Scan TreeScan.Library Inputs Inputs.Archive.Links
open Inaccessible.Induction.Transfer.Funded (Model)
open Frozen (guardedBy addressOf late original filterCode filteredAt requirement)
open Arithmetic.Certificate.Parameter.Gates (reflect relates)
variable {M : Model} {scanner : Program 3}

def filterLaw (gt : 3 < slot.arity) (z base : Term n) :
    Procedure slot Δ (relates (guardedBy z base) (.binary filterCode z base)) := by
  have h := Arithmetic.Certificate.Parameter.Gates.reflect (Δ := Δ) gt (Fin.cases z (Fin.cases base Fin.elim0))
    (guardedBy (.var (n := 2) 0) (.var 1))
    (Inputs.Test.plainOf (.imp (.eq _ _) (.imp (.eq _ _) (.eq _ _))))
  simp only [guardedBy,addressOf,late,key,hd,frameOf,fst,snd,Internal.lower,mem,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,numberSubst,Term.subst,Fin.cases_zero] at h
  exact h

def jointLaw (gt : 3 < slot.arity) (M : Model) (k : Nat) (scanner : Program 3) (z a : Term n) :
    Procedure slot Δ (relates (requirement M k scanner z a) (.binary (Frozen.inspect M k scanner) z a)) := by
  have h := Arithmetic.Certificate.Parameter.Gates.reflect (Δ := Δ) gt (Fin.cases z (Fin.cases a Fin.elim0))
    (requirement M k scanner (.var (n := 2) 0) (.var 1))
    (Inputs.Test.plainOf (.conj (.eq _ _) (.imp (.eq _ _) (.imp (.eq _ _) (.eq _ _)))))
  simp only [requirement,Inputs.Archive.Entries.valid,Frozen.original,guardedBy,addressOf,late,key,hd,frameOf,
    fst,snd,Internal.lower,mem,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
    Term.subst_one,numberSubst,Term.subst,Fin.cases_zero] at h
  exact h

def jointPoint (gt : 3 < slot.arity) (M : Model) (k : Nat) (scanner : Program 3) (a : Term n) :
    Point slot (packedInspect M k scanner) filterCode (Frozen.inspect M k scanner) a (original a) a := by
  intro Γ v saved filter
  exact .impElim (jointLaw gt M k scanner v a).conjLeft
    (join gt saved (.impElim (filterLaw gt v (original a)).conjRight filter))

def combined (room : SeedRoom k slot) (h : Procedure slot Δ (Frozen.journal M k scanner a g)) :
    Procedure slot Δ (Frozen.holds M k scanner a g) := by
  have point : Point slot (packedInspect M k scanner) filterCode (Frozen.inspect M k scanner)
      (rise a) (Frozen.original (rise a)) (rise a) := jointPoint room.wide M k scanner (rise a)
  have e : original (rise a) = rise (original a) := by
    simp only [Frozen.original,rise,fst,snd,Term.rename_unary]
  rw [e] at point
  exact combine room point h.conjLeft h.conjRight

end Entries

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
