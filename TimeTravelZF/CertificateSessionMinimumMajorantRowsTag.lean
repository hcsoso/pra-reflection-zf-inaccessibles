import TimeTravelZF.CertificateSessionMinimumMajorantRowsSlot
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses modeAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Arithmetic.Certificate.Parameter
open Depth.Ledger
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (syncSaved)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Service.Regular
open Annotation (counter)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Service.Least (formulas replies certificates)


open Arithmetic.Certificate.Majorant
open Arithmetic.Certificate.MinimumRebuildCode (Produces)

namespace AgreementCost

open TreeScan.Library TreeScan.Library.Partial
open Source.Quote (form num lit mk)
open Library.Encode (val)
open Arithmetic.Certificate.Majorant (left right)
open Arithmetic.Certificate (term)


open Script.Scan Lowering
open Rename

def labelOf : E n → Nat
  | .lit _ => 0
  | .bound _ => 1
  | .next _ => 2
  | .bin m .. => Partial.key m

def payloadOf : E n → Term n
  | .lit t => t
  | .bound i => .numeral i
  | .next a => Partial.encode a
  | .bin _ a b => .binary .pairCode (Partial.encode a) (Partial.encode b)

def incAt (j : Nat) (x : Term n) :=
  if j = 0 then tagTerm 0 (.unary .succ x) else tagTerm 2 (tagTerm j x)

def combineAt (m : Bool) (j k : Nat) (x y : Term n) :=
  if j = 0 ∧ k = 0 then tagTerm 0 (.binary (op m) x y)
  else joinCode (Partial.key m) (tagTerm j x) (tagTerm k y)

theorem partEq (t : E n) :
    Partial.encode t = tagTerm (labelOf t) (payloadOf t) := by cases t <;> rfl

theorem incAtEq (t : E n) :
    Partial.encode (inc t) = incAt (labelOf t) (payloadOf t) := by
  cases t with
  | bin m _ _ => cases m <;> rfl
  | _ => rfl

theorem combineAtEq (m : Bool) (t u : E n) :
    Partial.encode (Partial.combine m t u) = combineAt m (labelOf t) (labelOf u) (payloadOf t) (payloadOf u) := by
  have ne (b : Bool) : Partial.key b ≠ 0 := by cases b <;> decide
  cases t <;> cases u <;> simp [Partial.combine,Partial.encode,combineAt,joinCode,labelOf,payloadOf,ne]

theorem labels {X : Aux.F → Formula n} (t : Aux.F → E n)
    (h : ∀ j, ∀ r : Aux.F → Aux.F, NegLift.Syntax r → (∀ A, labelOf (t (r A)) = j) →
      Der (fun A => X (r A))) : Der X := by
  have helper (k : Nat) (s : Aux.F → Aux.F) (hs : NegLift.Syntax s)
      (le : ∀ A, labelOf (t (s A)) ≤ k) : Der (fun A => X (s A)) := by
    induction k generalizing s with
    | zero => exact h 0 s hs (fun A => Nat.eq_zero_of_le_zero (le A))
    | succ k ih =>
      refine branches (fun A => labelOf (t (s A)) = k+1) ?_ ?_
      · intro r hr eq
        exact h _ (fun A => s (r A)) (pull (f := fun A => formulaCode (s A)) hs hr) eq
      · intro r hr ne
        exact ih (fun A => s (r A)) (pull (f := fun A => formulaCode (s A)) hs hr)
          (fun A => Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (le _) (ne A)))
  refine helper 4 id ⟨.same,fun _ => Nat.le_refl _⟩ (fun A => ?_)
  change labelOf (t A) ≤ 4
  cases t A with
  | bin m _ _ => cases m <;> simp only [labelOf,Partial.key] <;> decide
  | _ => simp only [labelOf] <;> decide

theorem restrictEq {x y : Aux.F → Term n} (e : Equal x y)
    {r : Aux.F → Aux.F} (hr : NegLift.Syntax r) :
    Equal (fun A => x (r A)) (fun A => y (r A)) := by
  obtain ⟨p,hp⟩ := e.cert
  exact ⟨pull e.src hr,pull e.dst hr,fun A => p (r A),pull hp hr⟩

theorem payloadSmall {t : Aux.F → E n} {j : Nat}
    (e : Small (fun A => Partial.encode (t A))) (eq : ∀ A, labelOf (t A) = j) :
    Small (fun A => payloadOf (t A)) := by
  simp only [partEq,eq] at e
  change Below (fun A => Coding.node 1 (Coding.node 2 (Coding.node (Arithmetic.Certificate.program .nodeCode)
    (Coding.node (term (Term.numeral (n := n) j)) (Coding.node (term (payloadOf (t A))) 0))))) at e
  exact e.second.second.second.second.first

end AgreementCost

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
