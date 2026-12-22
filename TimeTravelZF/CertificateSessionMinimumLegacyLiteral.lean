import TimeTravelZF.CertificateSessionMinimumLegacy
import TimeTravelZF.CertificateSessionMinimumLiteral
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

namespace MinimumBody

namespace Legacy

def proof (D : Session) (A : Aux.F) (t : Term n) :
    Proof [] (linked (Minimum.Gate.code A) (entry D A) t) := by
  let Γ := [Formula.eq (.unary (Minimum.Gate.code A) (Frozen.callAddress t)) .one]
  have h : Proof Γ (Service.Least.Search.bodyMatches A (branchArgument t)
      (branchProofs t) (branchFormula t)) :=
    Minimum.Gate.read A (.logical (.premise .zero))
  let σ : Fin 1 → Term n := Fin.cases .zero Fin.elim0
  have read (x : Term 1) := Inputs.Test.termEq (Δ := Γ) σ x
  have q := read (Minimum.question A)
  have r := read (Minimum.receiver A)
  have p := read (Minimum.parameters A)
  simp only [Minimum.question,Minimum.receiver,Minimum.parameters,Minimum.rest,Exit.neg,TreeScan.push,
    tagTerm,Travel.pair,TreeScan.Library.Encode.val,Term.subst_binary,Term.subst_zero,History.numberSubst] at q r p
  exact .impIntro (.conjIntro (h.conjLeft.eqTrans q.symmEq) (.conjIntro h.conjRight.conjLeft
    (.conjIntro h.conjRight.conjRight.conjLeft (h.conjRight.conjRight.conjRight.eqTrans
      (mapTwo .nodeCode r.symmEq
        (mapTwo (Lists.transform Minimum.entryCode) (.refl _) p.symmEq))))))

def literal (D : Session) (A : Aux.F) (t : Term n)
    (bound : Slot.formulaPeak (linked (Minimum.Gate.code A) (entry D A) (.var (n := 1) 0)) < slot.arity) :
    Procedure slot Δ (linked (Minimum.Gate.code A) (entry D A) t) := by
  let σ : Fin 1 → Term n := Fin.cases t Fin.elim0
  have h := Procedure.fixed (slot := slot) (Γ := Δ) σ (proof D A (.var 0)) bound
  have sub : (linked (Minimum.Gate.code A) (entry D A) (.var 0)).subst σ =
      linked (Minimum.Gate.code A) (entry D A) t := by
    simp only [linked,matchesAt,Formula.subst,Term.subst_unary,Term.subst_one,hitSub]
    (subst_formulas Frozen.callAddress Collect.Shared.keyAt context trees target)
    all_goals simp only [Term.subst]
    all_goals rfl
  rw [← sub]
  exact h

def ofRestart (gt : 3 < slot.arity) (A : Aux.F)
    (bound : Slot.formulaPeak (linked (Minimum.Gate.code A) (entry D A) (.var (n := 1) 0)) < slot.arity)
    (body : RestartAt slot D a table t (entry D A)) :
    Procedure slot Δ (witness D a table t (Minimum.Gate.code A) (entry D A)) :=
  join gt (literal D A t bound) (singleOfRestart body)

end Legacy
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
