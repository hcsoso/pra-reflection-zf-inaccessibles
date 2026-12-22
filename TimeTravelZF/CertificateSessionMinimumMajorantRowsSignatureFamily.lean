import TimeTravelZF.CertificateSessionMinimumMajorantRowsSignatureState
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
set_option maxHeartbeats 160000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Service.Least (formulas replies certificates)


open Arithmetic.Certificate.Majorant
open Arithmetic.Certificate.MinimumRebuildCode (Produces)


open Source.Quote (form num)
open Library.Encode (val)
open Arithmetic.Certificate (term program)
open Arithmetic.Certificate.Majorant.NegLift
namespace InverseCost
variable {u v : Aux.F → Aux.F} {σ : Aux.F → Nat → Aux.Num}
variable {x y a b c d : Term n}

open Track.Batch.Numerical
open ObjectWalk
open Inputs.Archive.Links.Cert.Vault.Dynamic (reveal)
open Inputs.Archive.Links.Cert.Vault.Dynamic.Project (splitPair)
variable {f r t q u₀ g h : Term n}


open SignatureCost (unpack sm tagSub)
variable {w : Aux.F → State n}

def arg : Aux.F → Aux.Num
  | .row a _ => a
  | _ => .zero

def ind : Aux.F → Nat
  | .row _ i => i
  | _ => 0

theorem rowView (A : Aux.F) (e : NegLift.tag A = 5) :
    A = Aux.F.row (arg A) (ind A) := by
  cases A <;> first | rfl | simp [NegLift.tag] at e

theorem prices {a b : Aux.F → Program 2}
    (h : Priced (fun A => Lowering.fixed 5 (Source.Quote.mk (a A) (b A)))) :
    Priced a ∧ Priced b := by
  have p := SignatureCost.price h
  constructor
  · apply p.congr
    intro A
    exact Nat.le_of_lt (Nat.lt_trans left (Nat.lt_trans Arithmetic.Certificate.Majorant.right
      (Nat.lt_trans Arithmetic.Certificate.Majorant.right Arithmetic.Certificate.Majorant.right)))
  · apply p.congr
    intro A
    exact Nat.le_of_lt (Nat.lt_trans left (Nat.lt_trans Arithmetic.Certificate.Majorant.right
      (Nat.lt_trans Arithmetic.Certificate.Majorant.right
        (Nat.lt_trans Arithmetic.Certificate.Majorant.right Arithmetic.Certificate.Majorant.right))))

attribute [local irreducible] Arithmetic.Certificate.term Arithmetic.Certificate.program Coding.node

theorem rowLaw (e : ∀ A, NegLift.tag (u A) = 5) (hu : NegLift.Syntax u)
    (hs : NegLift.Syntax (fun A => (u A).substN (σ A))) (p : Cheap w) :
    Der (fun A => claim n (u A) (σ A) (w A)) := by
  have eq : u = fun A => Aux.F.row (arg (u A)) (ind (u A)) := funext fun A => rowView _ (e A)
  rw [eq] at hu hs ⊢
  obtain ⟨ha,hc⟩ := prices (a := fun A => num (arg (u A)))
    (b := fun A => Source.Quote.lit (ind (u A))) (codePrice hu)
  have hb := (prices (a := fun A => num (Aux.subTerm (σ A) (arg (u A))))
    (b := fun A => Source.Quote.lit (ind (u A))) (codePrice hs)).1
  have a := readVal (n := n) ha
  have b := readVal (n := n) hb
  have c := readVal (n := n) hc
  exact bring p (readTag 5 (Reads.binary .pairCode b c)).out
    (readTag 5 (Reads.binary .pairCode a c)).out
    (rowCost b.out.dst a.out.dst c.out.dst p.f p.r p.t p.q p.z)

theorem fixed (A : Aux.F) (s : Nat → Aux.Num) (lt : NegLift.tag A < 5) :
    A.substN s = A := by
  cases A <;> first | rfl | simp [NegLift.tag] at lt

theorem atomLaw (j : Nat) (lo : j < 8) (e : ∀ A, NegLift.tag (u A) = j) (hu : NegLift.Syntax u)
    (hs : NegLift.Syntax (fun A => (u A).substN (σ A))) (p : Cheap w) :
    Der (fun A => claim n (u A) (σ A) (w A)) := by
  have l := SignatureCost.unpack (n := n) e hu
  by_cases h : j < 5
  · have same : (fun A => (u A).substN (σ A)) = u :=
      funext fun A => fixed _ _ ((e A).symm ▸ h)
    change Der (fun A => law (val (form ((fun B => (u B).substN (σ B)) A))) (val (form (u A)))
      (w A).f (w A).r (w A).t (w A).q (w A).z)
    rw [same]
    exact bring p l l (sameCost j lo (sm l.dst) p.f p.r p.t p.q p.z)
  by_cases he : j = 5
  · subst j
    exact rowLaw e hu hs p
  have r := SignatureCost.unpack (n := n) (u := fun A => (u A).substN (σ A))
    (fun A => (tagSub (u A) (σ A)).trans (e A)) hs
  exact bring p r l (numCost j (by omega) lo (sm r.dst) (sm l.dst) p.f p.r p.t p.q p.z)

theorem rules : Rules (plan n) (claim n) where
  atom j lo u σ w e h k p := atomLaw j lo e h k (cheap (w := w) p)
  conj u v σ w hu hs hv ht h a b := by
    have p := cheap (w := w) h
    exact bring p (pairBound hs ht) (pairBound hu hv)
      (useLaw (useLaw (bothCost (readVal (codePrice hs)).out.dst (readVal (codePrice hu)).out.dst
        (readVal (codePrice ht)).out.dst (readVal (codePrice hv)).out.dst p.f p.r p.t p.q p.z) a) b)
  neg u σ w hu hs h a := by
    have p := cheap (w := w) h
    have l := readVal (n := n) (codePrice hs)
    have r := readVal (n := n) (codePrice hu)
    exact bring p (readTag 8 l).out (readTag 8 r).out
      (useLaw (negCost l.out.dst r.out.dst p.f p.r p.t p.q p.z) a)
  obj u σ w hu hs h a := by
    have p := cheap (w := w) h
    have l := readVal (n := n) (codePrice hs)
    have r := readVal (n := n) (codePrice hu)
    exact bring p (readTag 10 l).out (readTag 10 r).out
      (useLaw (objCost l.out.dst r.out.dst p.f p.r p.t p.q p.z) a)
  num u σ w hu hs h a := by
    have p := cheap (w := w) h
    have l := readVal (n := n) (codePrice hs)
    have r := readVal (n := n) (codePrice hu)
    exact bring p (readTag 11 l).out (readTag 11 r).out
      (useLaw (bindNumCost l.out.dst r.out.dst p.f p.r p.t p.q p.z) a)

end InverseCost

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
