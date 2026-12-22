import TimeTravelZF.CertificateSessionMinimumRebuildCodePrograms
import TimeTravelZF.CertificateSessionMinimumFuelSub
import TimeTravelZF.CertificateSessionMinimumCapacityCost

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


namespace Opaque
open Arithmetic.Certificate
open Arithmetic.Certificate.GateCode (Generates)
open Arithmetic.Certificate.MinimumRebuildCode (Produces)
open Scan (cons)
open Pattern (consEval numeralEval)
open Inaccessible.Induction.Transfer
open Legacy (liftTest)
set_option pp.maxSteps 180


open Arithmetic.Stopping (two)
open Pattern (eval)
open Slot.MinimumSize
open Deduction Deduction.Permanent Launch Launch.BankSeed.Numerals
open TreeScan.Travel.Grid Script.Scan

def openOutput (k : Nat) (A : Aux.F) (a t u : Term n) : Output n :=
  let g := Launch.root k u a
  let N := (History.header g).budget
  let z := Collect.Shared.keyAt t
  let x := valueAt k N (branchArgument t) (branchProofs t) (branchFormula t)
  let c := returnedTree k N (branchArgument t) (branchProofs t) (branchFormula t)
  let w := Minimum.Reply.base (Annotation.frame (note z))
  let shelf := snd (snd (localData t))
  let trees := Service.Least.certificates A (note z) x c (savedXs z) (savedTrees shelf z)
  ⟨.unary .succ (clock t), fst (papers t), snd (papers t), fst (localData t), w, shelf,
    Minimum.goal A, Service.Least.replies x (savedXs z), trees⟩

def body (k : Nat) (A : Aux.F) (a t u : Term n) :=
  (openOutput k A a t u).encode (originAt t)

def opened (k : Nat) (A : Aux.F) := body k A (.var (n := 3) 0) (.var 1) (.var 2)
def inputs (f : Program 1) : List (Term 2) := [.var 0,.var 1,.unary (packedCost f) (.var 0)]
def plug (f : Program 1) (i : Fin 3) := (inputs f).get i

theorem rootSub {m : Nat} (σ : Fin n → Term m) (k : Nat) (u a : Term n) :
    (Launch.root k u a).subst σ = Launch.root k (u.subst σ) (a.subst σ) := by
  simp only [Launch.root,packInput,limit,Launch.amount,BankSeed.log,BankSeed.board,BankSeed.before,BankSeed.priorPages,
    BankSeed.tape,BankSeed.births,Permanent.insert,insertLabel,level,Permanent.pages,Permanent.second,Permanent.first,Permanent.opening,
    Permanent.table,afterBirth,enlarged,Permanent.glue,Permanent.arrows,roofLabel,
    Deduction.Target.savedPage,chargedBody,Target.body,Deduction.Target.pair,parts,companions,addMove,
    Action.tag,Source.cell,Permanent.roof,batch,Travel.pair,fst,snd,Term.subst_binary,Term.subst_unary,
    Term.subst_ternary,Term.subst_zero,Term.subst_one,numberSubst]

theorem bodySub {m : Nat} (σ : Fin n → Term m) (k : Nat) (A : Aux.F) (a t u : Term n) :
    (body k A a t u).subst σ = body k A (a.subst σ) (t.subst σ) (u.subst σ) := by
  simp only [body,openOutput,Output.encode,originAt,Replay.SetReply.Ticket.MobilePair.Left.Register.pack,Travel.pair,Term.subst_binary,Service.Least.Output.substCertificates]
  (subst_formulas Output.encode Collect.Shared.keyAt branchArgument branchProofs branchFormula
    valueAt returnedTree Minimum.Reply.base Service.Least.replies savedTrees savedXs Minimum.goal)
  all_goals simp only [rootSub,History.header,clock,localData,papers,fst,snd,Term.subst_unary]
  all_goals rfl

theorem plugEq (D : Session) (A : Aux.F) :
    (opened D.k A).subst (plug D.fuel) = next D A (.var 0) (.var 1) := by
  rw [opened,bodySub]
  rfl

theorem producesOpen (k : Nat) : Produces (opened k) := by
  change Produces (fun A => opened k A)
  simp only [opened,body,openOutput,Output.encode,Replay.SetReply.Ticket.MobilePair.Left.Register.pack]
  exact Produces.paired (Produces.fixed _)
    (Produces.paired (Produces.fixed _)
      (Produces.paired (Produces.paired (Produces.joined Produces.goal (Produces.tagged 8 Produces.goal))
        (Produces.fixed _)) (Produces.paired (Produces.certs _ _ _ _ _)
          (Produces.paired Produces.goal (Produces.fixed _)))))


open Collect.Shared.Reentry.MinimumRows.Size

theorem openCost (k : Nat) (A B : Aux.F) : cost (opened k A) = cost (opened k B) := by
  simp only [opened,body,openOutput,Output.encode,Replay.SetReply.Ticket.MobilePair.Left.Register.pack,
    Travel.pair,Slot.MinimumSize.binary,certCost A B,goalCost A B,Service.Least.two,TreeScan.push,Exit.neg]

def fuelWidth (k : Nat) :=
  (max (cost (opened k (.roof 0))) (Slot.peak Program.leftCode)).succ

end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
