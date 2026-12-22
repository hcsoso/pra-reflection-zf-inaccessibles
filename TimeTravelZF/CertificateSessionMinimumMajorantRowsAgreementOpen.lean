import TimeTravelZF.CertificateSessionMinimumMajorantRowsAgreementClose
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

open Arithmetic.Certificate (program)
open Arithmetic.Certificate.GateCode (Generates)
open TreeScan.Library.Encode (val)
open Source.Quote (form)
open Script.Scan


namespace AgreementCost
open TreeScan.Library.Partial.Walk (entry run)
open TreeScan.Library.Partial


open Arithmetic.Certificate.Majorant.NegLift (Syntax Plan)


attribute [local irreducible] Arithmetic.Certificate.term
variable {p : Aux.F → Position n} {f : Aux.F → Aux.F} {src : Bool}
variable {w x : Aux.F → Term n}

open Source.Quote (num)
open Coding (left_le_pair right_le_pair)
open Library.Partial (termLabel)

def Opening (n : Nat) :=
  ∀ {d : Aux.F → Nat} {x w : Aux.F → Term n} {t : Aux.F → Aux.Num},
    Small (fun A => Term.numeral (n := n) (d A)) → Small x → Small w →
    Below (fun A => (t A).code) →
    Equal (fun A => targetAt false (termLabel (d A+1) (w A) (t A)) (.numeral (d A)) (x A))
      (fun A => termLabel (d A) (Env.extended true (w A) (x A)) (t A))

theorem codes {j : Nat} {a b : Aux.F → Nat}
    (h : Below (fun A => Coding.node j (Coding.pair (a A) (b A)))) :
    Below a ∧ Below b :=
  ⟨h.second.congr (fun _ => left_le_pair ..),h.second.congr (fun _ => right_le_pair ..)⟩

theorem openingAt (op : Opening n) (hp : Below (fun A => cost (p A)))
    {t : Aux.F → Aux.Num} (ht : Below (fun A => (t A).code)) :
    Equal (fun A => targetAt false (termLabel ((p A).d+1) (p A).w (t A)) (.numeral (p A).d) (p A).v)
      (fun A => termLabel (p A).d (Env.extended true (p A).w (p A).v) (t A)) := by
  obtain ⟨hw,hv,_,_,hd⟩ := sizeParts hp
  exact op hd hv hw ht

theorem openLeaves (op : Opening n) : Leaves false n := by
  refine onAtoms ?_ ?_ ?_
  · intro a i p h hp
    have q := (codes (j := 5) (a := fun A => (a A).code) (b := i) h).1
    obtain ⟨_,v,r,u,d⟩ := sizeParts hp
    have left := openingAt op hp q
    have s := headSmall Library.Partial.fillCode (x := fun A => termLabel ((p A).d+1) (p A).w (a A))
      (y := fun A => Library.Partial.request (p A).d (p A).v) left.src
    exact useLaw (rowOpenBound s left.dst r u d v) left.cert
  · intro a b p h hp
    obtain ⟨q,f⟩ := codes (j := 6) (a := fun A => (a A).code) (b := fun A => (b A).code) h
    obtain ⟨_,v,r,u,d⟩ := sizeParts hp
    have l := openingAt op hp q
    have t := openingAt op hp f
    have s₁ := headSmall Library.Partial.fillCode (x := fun A => termLabel ((p A).d+1) (p A).w (a A))
      (y := fun A => Library.Partial.request (p A).d (p A).v) l.src
    have s₂ := headSmall Library.Partial.fillCode (x := fun A => termLabel ((p A).d+1) (p A).w (b A))
      (y := fun A => Library.Partial.request (p A).d (p A).v) t.src
    exact useLaw (useLaw (pairRuleBound false 6 (by decide) s₁ s₂ l.dst t.dst r u d v) l.cert) t.cert
  · intro a b p h hp
    obtain ⟨q,f⟩ := codes (j := 7) (a := fun A => (a A).code) (b := fun A => (b A).code) h
    obtain ⟨_,v,r,u,d⟩ := sizeParts hp
    have l := openingAt op hp q
    have t := openingAt op hp f
    have s₁ := headSmall Library.Partial.fillCode (x := fun A => termLabel ((p A).d+1) (p A).w (a A))
      (y := fun A => Library.Partial.request (p A).d (p A).v) l.src
    have s₂ := headSmall Library.Partial.fillCode (x := fun A => termLabel ((p A).d+1) (p A).w (b A))
      (y := fun A => Library.Partial.request (p A).d (p A).v) t.src
    exact useLaw (useLaw (pairRuleBound false 7 (by decide) s₁ s₂ l.dst t.dst r u d v) l.cert) t.cert

def stripRule (a b : Term n) : Proof []
    (.imp (.eq a (tagTerm 11 b)) (.eq (tl a) b)) := by
  refine .impIntro ?_
  have h : Proof [.eq a (tagTerm 11 b)] (.eq a (tagTerm 11 b)) := here
  exact (mapOne .rightCode (mapOne .pred h)).eqTrans (tailEq _ _)


end AgreementCost
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
