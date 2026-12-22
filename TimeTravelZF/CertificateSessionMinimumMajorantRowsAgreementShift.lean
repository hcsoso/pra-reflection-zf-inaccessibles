import TimeTravelZF.CertificateSessionMinimumMajorantRowsUnderBase
import TimeTravelZF.CertificateSessionMinimumMajorantRowsAgreementOpened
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

open Library.Partial (termLabel)

def Shifting (n : Nat) :=
  ∀ {d : Aux.F → Nat} {x w : Aux.F → Term n} {t : Aux.F → Aux.Num},
    Small (fun A => Term.numeral (n := n) (d A)) → Small x → Small w →
    Below (fun A => (t A).code) →
    Equal (fun A => termLabel (d A) (Env.extended true (w A) (x A))
      (Aux.subTerm (shiftAt (d A)) (t A))) (fun A => termLabel (d A) (w A) (t A))

def leftLabel (p : Position n) (F : Aux.F) :=
  Library.Partial.label (Env.extended true p.w p.v) p.d (F.substN (shiftAt p.d))

def rightLabel (p : Position n) (F : Aux.F) := Library.Partial.label p.w p.d F

def shiftLaw (F : Aux.F) (_ : Nat → Aux.Num) (p : Position n) :=
  Formula.eq (leftLabel p F) (rightLabel p F)

def Related (p : Aux.F → Position n) (f : Aux.F → Aux.F) :=
  Equal (fun A => leftLabel (p A) (f A)) (fun A => rightLabel (p A) (f A))

theorem unpackEq {a b : Aux.F → Term n} (h : Der (fun A => .eq (a A) (b A))) : Equal a b := by
  have e := h
  obtain ⟨q,hq⟩ := h
  have z := (Below.rawHead (p := q) hq).second
  change Below (fun A => Coding.node 1
    (Coding.node (Arithmetic.Certificate.term (a A)) (Arithmetic.Certificate.term (b A)))) at z
  exact ⟨z.second.first,z.second.second,e⟩

theorem tagEq (j : Nat) {a b : Aux.F → Term n} (h : Equal a b) :
    Equal (fun A => tagTerm j (a A)) (fun A => tagTerm j (b A)) :=
  Equal.binary .nodeCode (.fixed (.refl _)) h

theorem combineEq (j : Nat) {a b c e : Aux.F → Term n} (l : Equal a b) (r : Equal c e) :
    Equal (fun A => joinCode j (a A) (c A)) (fun A => joinCode j (b A) (e A)) :=
  tagEq j (Equal.binary .pairCode l r)

theorem scalar (s : Shifting n) (hp : Below (fun A => cost (p A))) {t : Aux.F → Aux.Num}
    (ht : Below (fun A => (t A).code)) :
    Equal (fun A => termLabel (p A).d (Env.extended true (p A).w (p A).v)
      (Aux.subTerm (shiftAt (p A).d) (t A))) (fun A => termLabel (p A).d (p A).w (t A)) := by
  obtain ⟨w,x,_,_,d⟩ := sizeParts hp
  exact s d x w ht

theorem simple {j : Nat} (hj : j < 5) (he : ∀ A, NegLift.tag (f A) = j) :
    Related p f := by
  have a (A : Aux.F) : leftLabel (p A) (f A) = tagTerm j .zero := by
    unfold leftLabel
    rw [staticLabel,SignatureCost.tagSub,he]
    rw [SignatureCost.tagSub,he]; exact hj
  have b (A : Aux.F) : rightLabel (p A) (f A) = tagTerm j .zero := by
    unfold rightLabel
    rw [staticLabel,he]
    rw [he]; exact hj
  unfold Related
  rw [funext a,funext b]
  exact .fixed (.refl _)

theorem shiftRules (s : Shifting n) : NegLift.Rules (plan n) shiftLaw where
  atom j hj f _ p he hf _ hp := by
    by_cases h : j < 5
    · exact (simple (p := p) h he).cert
    have cases : j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases cases with rfl | rfl | rfl
    · have found (A : Aux.F) : ∃ z : Aux.Num × Nat, f A = .row z.1 z.2 := by
        have q := he A
        revert q
        cases f A <;> intro q <;> simp only [NegLift.tag] at q <;> first | contradiction | exact ⟨(_, _),rfl⟩
      let a A := (Classical.choose (found A)).1
      let b A := (Classical.choose (found A)).2
      have eq : f = fun A => .row (a A) (b A) := funext (fun A => Classical.choose_spec (found A))
      rw [eq] at hf ⊢
      exact (tagEq 5 (scalar s hp (t := a)
        (codes (j := 5) (a := fun A => (a A).code) (b := b) hf).1)).cert
    · have found (A : Aux.F) : ∃ z : Aux.Num × Aux.Num, f A = .numEq z.1 z.2 := by
        have q := he A
        revert q
        cases f A <;> intro q <;> simp only [NegLift.tag] at q <;> first | contradiction | exact ⟨(_, _),rfl⟩
      let a A := (Classical.choose (found A)).1
      let b A := (Classical.choose (found A)).2
      have eq : f = fun A => .numEq (a A) (b A) := funext (fun A => Classical.choose_spec (found A))
      rw [eq] at hf ⊢
      obtain ⟨q,t⟩ := codes (j := 6) (a := fun A => (a A).code) (b := fun A => (b A).code) hf
      exact (combineEq 6 (scalar s hp q) (scalar s hp t)).cert
    · have found (A : Aux.F) : ∃ z : Aux.Num × Aux.Num, f A = .lt z.1 z.2 := by
        have q := he A
        revert q
        cases f A <;> intro q <;> simp only [NegLift.tag] at q <;> first | contradiction | exact ⟨(_, _),rfl⟩
      let a A := (Classical.choose (found A)).1
      let b A := (Classical.choose (found A)).2
      have eq : f = fun A => .lt (a A) (b A) := funext (fun A => Classical.choose_spec (found A))
      rw [eq] at hf ⊢
      obtain ⟨q,t⟩ := codes (j := 7) (a := fun A => (a A).code) (b := fun A => (b A).code) hf
      exact (combineEq 7 (scalar s hp q) (scalar s hp t)).cert

  conj f g _ p _ _ _ _ _ l r := by
    have a : Related p f := unpackEq l
    have b : Related p g := unpackEq r
    exact (combineEq 9 a b).cert
  neg f _ p _ _ _ l := by
    have a : Related p f := unpackEq l
    exact (tagEq 8 a).cert
  obj f _ p _ _ _ l := by
    have a : Related p f := unpackEq l
    exact (tagEq 10 a).cert
  num f _ p _ _ _ l := by
    have a : Related (fun A => (p A).next) f := unpackEq l
    exact (tagEq 11 a).cert

end AgreementCost
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
