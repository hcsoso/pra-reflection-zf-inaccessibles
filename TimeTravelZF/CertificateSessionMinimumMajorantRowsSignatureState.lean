import TimeTravelZF.CertificateSessionMinimumMajorantRowsAgreementFrame
import TimeTravelZF.CertificateSessionMinimumMajorantRowsSignatureRules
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
set_option maxHeartbeats 400000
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


attribute [local irreducible] Arithmetic.Certificate.term Arithmetic.Certificate.program

structure State (n : Nat) where
  f : Term n
  r : Term n
  t : Term n
  q : Term n
  z : Term n

def cost (v : State n) := Coding.node (term v.f) (Coding.node (term v.r) (Coding.node (term v.t) (Coding.node (term v.q) (term v.z))))

structure Cheap (v : Aux.F → State n) : Prop where
  f : Small (fun A => (v A).f)
  r : Small (fun A => (v A).r)
  t : Small (fun A => (v A).t)
  q : Small (fun A => (v A).q)
  z : Small (fun A => (v A).z)

variable {w : Aux.F → State n}

theorem cheap (h : Below (fun A => cost (w A))) : Cheap w := by
  unfold cost at h
  exact ⟨h.first,h.second.first,h.second.second.first,h.second.second.second.first,h.second.second.second.second⟩

theorem Cheap.bound (h : Cheap w) : Below (fun A => cost (w A)) :=
  Below.join h.f (Below.join h.r (Below.join h.t (Below.join h.q h.z)))

theorem oneArg (P : Program 1) {x : Aux.F → Term n} (hx : Small x) :
    Small (fun A => .unary P (x A)) :=
  AgreementCost.un P hx

theorem twoArg (P : Program 2) {x y : Aux.F → Term n} (hx : Small x) (hy : Small y) :
    Small (fun A => .binary P (x A) (y A)) :=
  (Equal.binary P (.refl hx) (.refl hy)).src

def plan (n : Nat) : Plan (State n) where
  cost := cost
  l v := { v with f := lhs v.f }
  r v := { v with f := rhs v.f }
  neg v := { v with f := tl v.f }
  obj v := ⟨tl v.f, .unary .pred v.r, .unary .pred v.t, .unary .pred v.q, v.z⟩
  num v := { v with f := tl v.f }
  grows w h := by
    have p := cheap h
    have a := oneArg .rightCode (oneArg .pred p.f)
    refine ⟨?_,?_,?_,?_,?_⟩ <;> apply Cheap.bound
    · exact ⟨oneArg .leftCode a,p.r,p.t,p.q,p.z⟩
    · exact ⟨oneArg .rightCode a,p.r,p.t,p.q,p.z⟩
    · exact ⟨a,p.r,p.t,p.q,p.z⟩
    · exact ⟨a,oneArg .pred p.r,oneArg .pred p.t,oneArg .pred p.q,p.z⟩
    · exact ⟨a,p.r,p.t,p.q,p.z⟩

def claim (n : Nat) : Family (State n) n :=
  fun A s v => law (val (form (A.substN s))) (val (form A)) v.f v.r v.t v.q v.z

theorem bring {g h a b : Aux.F → Term n} (p : Cheap w) (e : Equal g a) (d : Equal h b)
    (x : Der (fun A => law (a A) (b A) (w A).f (w A).r (w A).t (w A).q (w A).z)) :
    Der (fun A => law (g A) (h A) (w A).f (w A).r (w A).t (w A).q (w A).z) :=
  useLaw (useLaw (useLaw (transportCost e.src d.src e.dst d.dst p.f p.r p.t p.q p.z) e.cert) d.cert) x


end InverseCost

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
