import TimeTravelZF.CertificateSessionMinimumMajorantRowsAgreementLeaf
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

open Source.Quote (num mk)
open Arithmetic.Certificate.Majorant (right left)
variable {a b : Aux.F → Program 2} {j : Nat}

theorem unpackProgram (h : Priced (fun A => Lowering.fixed j (mk (a A) (b A)))) :
    Priced a ∧ Priced b := by
  have q := SignatureCost.price h
  change Below (fun A => Coding.node 3 (Coding.node 2 (Coding.node (Arithmetic.Certificate.program Program.pairCode)
    (Coding.node (Arithmetic.Certificate.program (a A)) (Coding.node (Arithmetic.Certificate.program (b A)) 0))))) at q
  exact ⟨q.second.second.second.first,q.second.second.second.second.first⟩

theorem quotedPair (h : Priced (fun A => Lowering.fixed j (mk (a A) (b A)))) :
    Equal (fun A => val (n := n) (Lowering.fixed j (mk (a A) (b A))))
      (fun A => joinCode j (val (a A)) (val (b A))) :=
  let q := unpackProgram h
  (readTag j (Reads.binary .pairCode (readVal q.1) (readVal q.2))).out

theorem staticLabel (F : Aux.F) (h : NegLift.tag F < 5) (w : Term n) (d : Nat) :
    Library.Partial.label w d F = tagTerm (NegLift.tag F) .zero := by
  cases F <;> first | rfl | contradiction

theorem staticStep (hj : j < 5) (he : ∀ A, NegLift.tag (f A) = j) (hf : Syntax f)
    (hp : Below (fun A => cost (p A))) :
    AtStep src p (fun A => (p A).source src (f A)) (fun A => (p A).target src (f A)) := by
  have lab (A : Aux.F) (w : Term n) (d : Nat) :
      Library.Partial.label w d (f A) = tagTerm j .zero :=
    (staticLabel _ (by rw [he]; exact hj) w d).trans (by rw [he])
  obtain ⟨_,_,r,u,d⟩ := sizeParts hp
  cases src
  · simp only [Position.source,Position.target,Bool.false_eq_true,ite_false,lab]
    exact atomRuleBound false j hj (a := fun _ => .zero) (.constant _) r u d (paramSmall false hp)
  · simp only [Position.source,Position.target,ite_true,lab]
    have q := SignatureCost.unpack (n := n) he hf
    exact replaceInput hp q (atomRuleBound true j hj (SignatureCost.sm q.dst) r u d (paramSmall true hp))


theorem closeRow {t : Aux.F → Aux.Num} {i : Aux.F → Nat}
    (h : Syntax (fun A => .row (t A) (i A))) (hp : Below (fun A => cost (p A))) :
    AtStep true p (fun A => (p A).source true (.row (t A) (i A)))
      (fun A => (p A).target true (.row (t A) (i A))) := by
  obtain ⟨_,_,r,u,d⟩ := sizeParts hp
  have g := codePrice h
  change Priced (fun A => Lowering.fixed 5 (mk (num (t A)) (Source.Quote.lit (i A)))) at g
  obtain ⟨l,m⟩ := unpackProgram g
  exact replaceInput hp (quotedPair g) (rowCloseBound (readVal l).out.src (readVal m).out.src
    r u d (paramSmall true hp))

theorem closePair (hj : j = 6 ∨ j = 7) (h : Priced (fun A => Lowering.fixed j (mk (a A) (b A))))
    (hp : Below (fun A => cost (p A))) :
    AtStep true p (fun A => val (Lowering.fixed j (mk (a A) (b A))))
      (fun A => joinCode j (targetAt true (val (a A)) (.numeral (p A).d) (Env.nums (p A).w))
        (targetAt true (val (b A)) (.numeral (p A).d) (Env.nums (p A).w))) := by
  obtain ⟨_,_,r,u,d⟩ := sizeParts hp
  obtain ⟨l,m⟩ := unpackProgram h
  have v := paramSmall true hp
  have x := (readVal (n := n) l).out.src
  have y := (readVal (n := n) m).out.src
  have left := Equal.refl (bin Library.Partial.closeCode x (bin .pairCode d v))
  have right := Equal.refl (bin Library.Partial.closeCode y (bin .pairCode d v))
  exact replaceInput hp (quotedPair h) (useLaw (useLaw
    (pairRuleBound true j hj x y left.src right.src r u d v) left.cert) right.cert)

end AgreementCost
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
