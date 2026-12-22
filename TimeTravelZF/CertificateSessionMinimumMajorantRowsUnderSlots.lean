import TimeTravelZF.CertificateSessionMinimumMajorantRowsUnderLeaves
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
set_option maxHeartbeats 250000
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
attribute [local irreducible] Arithmetic.Certificate.term

open Script.Scan Lowering


namespace Under
variable {i d : Aux.F → Nat} {v z : Aux.F → Term n}

theorem varFilled (hi : Below i) (hd : Below d) (hv : Small v) (hz : Small z) :
    Equal (fun A => .binary fillCode (Partial.encode (atDepth (d A+1) (z A) (i A))) (Partial.request (d A) (v A)))
      (fun A => Partial.encode (Partial.fill (d A) (v A) (atDepth (d A+1) (z A) (i A)))) := by
  apply eqOfDer
  apply branches (fun A => i A < d A)
  · intro r hr lt
    have a := pull hi hr
    have b := pull hd hr
    have c : Below (fun A => d (r A) - (i (r A) + 1)) := b.congr (fun _ => Nat.sub_le ..)
    have sum := sumEq (n := n) (i := fun A => i (r A) + 1) (a.apply .next) c
    have e := sum.changeRight (z := fun A => .numeral (d (r A)))
      (fun A => congrArg Term.numeral (Nat.add_sub_of_le (lt A)))
    have p := missBound (numeralSmall a) (numeralSmall b)
      (v := fun A => v (r A)) (pull hv hr) (numeralSmall c)
    simp only [atDepth,ite_eq_left (Nat.lt_succ_of_lt (lt _)),Partial.fill,ite_eq_right (Nat.ne_of_lt (lt _))]
    exact useLaw p e.cert
  · intro r hr ge
    apply branches (fun A => i (r A) = d (r A))
    · intro s hs eq
      simp only [atDepth,eq,ite_eq_left (Nat.lt_succ_self _),Partial.fill]
      exact hitBound (numeralSmall (pull (r := s) (pull (r := r) hd hr) hs)) (v := fun A => v (r (s A))) (pull (pull hv hr) hs)
    · intro s hs ne
      have gt (A : Aux.F) : ¬i (r (s A)) < d (r (s A))+1 := by
        have := ge (s A)
        have := ne A
        omega
      have c : Below (fun A => i (r (s A)) - (d (r (s A))+1)) :=
        (pull (pull hi hr) hs).congr (fun _ => Nat.sub_le ..)
      simp only [atDepth,ite_eq_right (gt _),Partial.fill]
      exact keepBound (bin getDefault (x := fun A => z (r (s A))) (pull (pull hz hr) hs) (numeralSmall c))
        (bin .pairCode (numeralSmall (pull (r := s) (pull (r := r) hd hr) hs)) (y := fun A => v (r (s A))) (pull (pull hv hr) hs))

theorem slotSame (hi : Below i) (_hd : Below d) (hv : Small v) (hz : Small z) :
    Equal (fun A => Partial.encode (Partial.fill (d A) (v A) (atDepth (d A+1) (z A) (i A))))
      (fun A => Partial.encode (atDepth (d A) (TreeScan.push (v A) (z A)) (i A))) := by
  apply eqOfDer
  apply branches (fun A => i A < d A)
  · intro r hr lt
    simp only [atDepth,ite_eq_left (Nat.lt_succ_of_lt (lt _)),ite_eq_left (lt _),Partial.fill,
      ite_eq_right (Nat.ne_of_lt (lt _))]
    exact (Equal.refl (bin .nodeCode (x := fun _ => .numeral 1) (Below.constant _)
      (numeralSmall (n := n) (pull hi hr)))).cert
  · intro r hr ge
    apply branches (fun A => i (r A) = d (r A))
    · intro s hs eq
      simp only [atDepth,eq,ite_eq_left (Nat.lt_succ_self _),Partial.fill,
        ite_eq_right (Nat.lt_irrefl _),Nat.sub_self]
      have p := firstBound (v := fun A => v (r (s A))) (z := fun A => z (r (s A)))
        (pull (pull hv hr) hs) (pull (pull hz hr) hs)
      exact (Equal.binary .nodeCode (x := fun _ => .numeral 0) (.refl (Below.constant _)) (eqOfDer p)).cert
    · intro s hs ne
      have gt (A : Aux.F) : ¬i (r (s A)) < d (r (s A))+1 := by
        have := ge (s A)
        have := ne A
        omega
      have sub (A : Aux.F) : i (r (s A)) - d (r (s A)) = (i (r (s A)) - (d (r (s A))+1))+1 := by
        have := gt A
        omega
      have c : Below (fun A => i (r (s A)) - (d (r (s A))+1)) :=
        (pull (pull hi hr) hs).congr (fun _ => Nat.sub_le ..)
      simp only [atDepth,ite_eq_right (gt _),ite_eq_right (ge _),Partial.fill,sub]
      have p := laterBound (v := fun A => v (r (s A))) (z := fun A => z (r (s A)))
        (pull (pull hv hr) hs) (pull (pull hz hr) hs) (numeralSmall c)
      exact (Equal.binary .nodeCode (x := fun _ => .numeral 0) (.refl (Below.constant _)) (eqOfDer p)).cert

end Under

end AgreementCost

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
