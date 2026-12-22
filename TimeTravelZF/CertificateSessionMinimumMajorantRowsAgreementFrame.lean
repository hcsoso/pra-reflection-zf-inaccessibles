import TimeTravelZF.CertificateSessionMinimumMajorantRowsAgreementInduction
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

open Arithmetic.Certificate (program)
open Arithmetic.Certificate.GateCode (Generates)
open TreeScan.Library.Encode (val)
open Source.Quote (form)
open Script.Scan


namespace AgreementCost
open TreeScan.Library.Partial.Walk (entry run)
open TreeScan.Library.Partial


open Arithmetic.Certificate.Majorant.NegLift (Syntax Plan)


variable {x y a b r u d v : Aux.F → Term n}

theorem headSmall (f : Program 2) (h : Small (fun A => .binary f (x A) (y A))) :
    Small x := by
  change Below (fun A => Coding.node 1 (Coding.node 2 (Coding.node (Arithmetic.Certificate.program f) (Coding.node (Arithmetic.Certificate.term (x A)) (Coding.node (Arithmetic.Certificate.term (y A)) 0))))) at h
  exact h.second.second.second.first

theorem un (f : Program 1) (h : Small x) : Small (fun A => .unary f (x A)) :=
  by
    change Below (fun A => Coding.node 1 (Coding.node 1 (Coding.node (Arithmetic.Certificate.program f)
      (Coding.node (Arithmetic.Certificate.term (x A)) 0))))
    exact (Below.constant 1).join ((Below.constant 1).join ((Below.constant _).join (h.join (.constant 0))))

theorem bin (f : Program 2) (h : Small x) (k : Small y) :
    Small (fun A => .binary f (x A) (y A)) :=
  (Equal.binary f (.refl h) (.refl k)).src

attribute [local irreducible] Arithmetic.Certificate.term

theorem pieces {src : Bool} (h : Der (fun A => go src (a A) (b A) (r A) (u A) (d A) (v A))) :
    Small a ∧ Small b := by
  obtain ⟨p,hp⟩ := h
  have z := (Below.rawHead (p := p) hp).second
  change Below (fun A => Coding.node 3 (Coding.node (Arithmetic.Certificate.formula (permit (a A) (r A) (u A) (d A) (v A)))
    (Arithmetic.Certificate.formula (.eq (Library.Partial.Walk.entry src (a A) (r A) (u A)) (b A))))) at z
  have q := z.second.second
  change Below (fun A => Coding.node 1 (Coding.node (Arithmetic.Certificate.term (Library.Partial.Walk.entry src (a A) (r A) (u A)))
    (Arithmetic.Certificate.term (b A)))) at q
  exact ⟨headSmall (x := a) (y := r) .pairCode (headSmall (x := fun A => Rename.key (a A) (r A)) (y := u) (paramCourse (Library.Partial.Walk.step src)) q.second.first),
    q.second.second⟩

structure Position (n : Nat) where
  w : Term n
  v : Term n
  r : Term n
  u : Term n
  d : Nat

def Position.next (p : Position n) : Position n :=
  {p with d := p.d+1, r := .unary .pred p.r}

def cost (p : Position n) :=
  Coding.node (Arithmetic.Certificate.term p.w) (Coding.node (Arithmetic.Certificate.term p.v) (Coding.node (Arithmetic.Certificate.term p.r) (Coding.node (Arithmetic.Certificate.term p.u) (Arithmetic.Certificate.term (Term.numeral (n := n) p.d)))))

theorem sizeParts {p : Aux.F → Position n} (h : Below (fun A => cost (p A))) :
    Small (fun A => (p A).w) ∧ Small (fun A => (p A).v) ∧ Small (fun A => (p A).r) ∧
    Small (fun A => (p A).u) ∧ Small (fun A => Term.numeral (n := n) (p A).d) := by
  unfold cost at h
  exact ⟨h.first,h.second.first,h.second.second.first,h.second.second.second.first,
    h.second.second.second.second⟩

def plan (n : Nat) : Plan (Position n) where
  cost := cost
  l := id
  r := id
  neg := id
  obj := id
  num := Position.next
  grows p h := by
    obtain ⟨a,b,c,e,f⟩ := sizeParts h
    exact ⟨h,h,h,h,a.join (b.join ((un .pred c).join (e.join (un .succ f))))⟩

def Position.source (p : Position n) (src : Bool) (F : Aux.F) :=
  if src then val (form F) else Library.Partial.label p.w (p.d+1) F

def Position.target (p : Position n) (src : Bool) (F : Aux.F) :=
  if src then Library.Partial.label p.w p.d F else Library.Partial.label (Env.extended true p.w p.v) p.d F

def Position.parameter (p : Position n) (src : Bool) := if src then Env.nums p.w else p.v

def stepLaw (src : Bool) (F : Aux.F) (_ : Nat → Aux.Num) (p : Position n) :=
  go src (p.source src F) (p.target src F) p.r p.u (.numeral p.d) (p.parameter src)


end AgreementCost
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
