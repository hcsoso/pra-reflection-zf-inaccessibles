import TimeTravelZF.CertificateSessionMinimumMajorantRowsAgreementFrame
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
variable {p : Aux.F → Position n} {f g : Aux.F → Aux.F} {src : Bool}
variable {a b c : Aux.F → Term n}

abbrev AtStep (src : Bool) (p : Aux.F → Position n) (a b : Aux.F → Term n) :=
  Der (fun A => go src (a A) (b A) (p A).r (p A).u (.numeral (p A).d) ((p A).parameter src))

theorem paramSmall (src : Bool) (h : Below (fun A => cost (p A))) :
    Small (fun A => (p A).parameter src) := by
  obtain ⟨w,v,_⟩ := sizeParts h
  cases src
  · exact v
  · exact un .rightCode (un Aux.Replay.Numeric.bindings w)

theorem replaceInput (hp : Below (fun A => cost (p A))) (eq : Equal a b) (q : AtStep src p b c) :
    AtStep src p a c := by
  obtain ⟨_,_,r,u,d⟩ := sizeParts hp
  exact useLaw (useLaw (changeRuleBound src eq.src eq.dst (pieces q).2 r u d (paramSmall src hp))
    eq.cert) q

theorem splitPair (hp : Below (fun A => cost (p A))) {e : Aux.F → Term n}
    (l : AtStep src p a b) (t : AtStep src p c e) :
    AtStep src p (fun A => joinCode 9 (a A) (c A)) (fun A => joinCode 9 (b A) (e A)) := by
  obtain ⟨_,_,r,u,d⟩ := sizeParts hp
  obtain ⟨s,x⟩ := pieces l
  obtain ⟨y,z⟩ := pieces t
  exact useLaw (useLaw (pass9Bound src s x y z r u d (paramSmall src hp)) l) t

theorem unary8 (hp : Below (fun A => cost (p A)))
    (h : AtStep src p a b) :
    AtStep src p (fun A => tagTerm 8 (a A)) (fun A => tagTerm 8 (b A)) := by
  obtain ⟨_,_,r,u,d⟩ := sizeParts hp
  obtain ⟨s,x⟩ := pieces h
  exact useLaw (pass8Bound src s x r u d (paramSmall src hp)) h

theorem unary10 (hp : Below (fun A => cost (p A)))
    (h : AtStep src p a b) :
    AtStep src p (fun A => tagTerm 10 (a A)) (fun A => tagTerm 10 (b A)) := by
  obtain ⟨_,_,r,u,d⟩ := sizeParts hp
  obtain ⟨s,x⟩ := pieces h
  exact useLaw (pass10Bound src s x r u d (paramSmall src hp)) h

theorem unary11 (hp : Below (fun A => cost (p A)))
    (h : AtStep src (fun A => (p A).next) a b) :
    AtStep src p (fun A => tagTerm 11 (a A)) (fun A => tagTerm 11 (b A)) := by
  obtain ⟨_,_,r,u,d⟩ := sizeParts hp
  obtain ⟨s,x⟩ := pieces h
  exact useLaw (pass11Bound src s x r u d (paramSmall src hp)) h


def Leaves (src : Bool) (n : Nat) :=
  ∀ j, j < 8 → ∀ (u : Aux.F → Aux.F) (p : Aux.F → Position n),
    (∀ A, NegLift.tag (u A) = j) → Syntax u → Below (fun A => cost (p A)) →
    AtStep src p (fun A => (p A).source src (u A)) (fun A => (p A).target src (u A))

theorem walkRules (leaves : Leaves src n) : NegLift.Rules (plan n) (stepLaw src) where
  atom j hj u _ p eq hu _ hp := leaves j hj u p eq hu hp
  conj f g σ p hf _ hg _ hp l t := by
    cases src
    · exact splitPair (p := p) hp (src := false) (a := fun A => (p A).source false (f A))
        (b := fun A => (p A).target false (f A)) (c := fun A => (p A).source false (g A))
        (e := fun A => (p A).target false (g A)) l t
    · exact replaceInput (p := p) (src := true) hp (pairBound hf hg)
        (splitPair (b := fun A => (p A).target true (f A)) (e := fun A => (p A).target true (g A)) hp l t)
  neg f σ p hf _ hp l := by
    cases src
    · exact unary8 (p := p) hp (src := false) (a := fun A => (p A).source false (f A))
        (b := fun A => (p A).target false (f A)) l
    · exact replaceInput (p := p) (src := true) hp (readTag 8 (readVal (codePrice hf))).out
        (unary8 (b := fun A => (p A).target true (f A)) hp l)
  obj f σ p hf _ hp l := by
    cases src
    · exact unary10 (p := p) hp (src := false) (a := fun A => (p A).source false (f A))
        (b := fun A => (p A).target false (f A)) l
    · exact replaceInput (p := p) (src := true) hp (readTag 10 (readVal (codePrice hf))).out
        (unary10 (b := fun A => (p A).target true (f A)) hp l)
  num f σ p hf _ hp l := by
    cases src
    · exact unary11 (p := p) hp (src := false) (a := fun A => (p A).next.source false (f A))
        (b := fun A => (p A).next.target false (f A)) l
    · exact replaceInput (p := p) (src := true) hp (readTag 11 (readVal (codePrice hf))).out
        (unary11 (b := fun A => (p A).next.target true (f A)) hp l)

end AgreementCost
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
