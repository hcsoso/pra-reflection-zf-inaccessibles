import TimeTravelZF.CertificateSessionMinimumMajorantRowsPair
import TimeTravelZF.CertificateSessionMinimumMajorantRowsPlan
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

open Service.Least (verified)
open Cert.Vault.Correspondence (agreement)
open Cert (pointer)
open NumericLift (rebuild castLink)
open Script.Scan TreeScan.Travel.Grid
open TreeScan.Library
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Arithmetic.Certificate.Majorant.Lift (Syntax Plan)
open Arithmetic.Certificate (term)
namespace RegularLift
variable {c d f h x y a u w z i j labels log bound : Term n}
open Coding
attribute [local irreducible] Arithmetic.Certificate.term

structure Place (n : Nat) where
  src : Term n
  dst : Term n
  val : Term n
  cert : Term n

namespace Place

def side (P : Place n) (dir : Term n → Term n) : Place n :=
  ⟨P.src,P.dst,dir P.val,dir P.cert⟩

def child (P : Place n) (num : Bool) : Place n :=
  ⟨Env.extended num P.src (lhs P.val),Env.extended num P.dst (lhs P.val),rhs P.val,lhs P.cert⟩

def cost (P : Place n) :=
  Coding.node (term P.src) (Coding.node (term P.dst) (Coding.node (term P.val) (term P.cert)))

theorem one (f : Program 1) {t : Aux.F → Term n} (h : Small t) :
    Small (fun A => Term.unary f (t A)) :=
  by
    let xs (A : Aux.F) : Fin 1 → Term n := Fin.cases (t A) Fin.elim0
    have hx : ∀ i, Small (fun A => xs A i) := Fin.cases h (fun j => Fin.elim0 j)
    exact Below.app (f := fun _ => f) (xs := xs) (.constant _) hx

theorem left {t : Aux.F → Term n} (h : Small t) : Small (fun A => lhs (t A)) :=
  one .leftCode (one .rightCode (one .pred h))

theorem right {t : Aux.F → Term n} (h : Small t) : Small (fun A => rhs (t A)) :=
  one .rightCode (one .rightCode (one .pred h))

theorem extend (num : Bool) {t u : Aux.F → Term n} (h : Small t) (w : Small u) :
    Small (fun A => Env.extended num (t A) (u A)) :=
  (Equal.binary (extendFrame num) (.refl h) (.refl w)).src

def plan (n : Nat) : Plan (Place n) where
  cost := cost
  l P := P.side lhs
  r P := P.side rhs
  obj P := P.child false
  num P := P.child true
  grows P h := by
    unfold cost at h
    have hx := h.second.second.first
    have hc := h.second.second.second
    have step (b : Bool) : Below (fun A => cost ((P A).child b)) :=
      (extend b h.first (left hx)).join
        ((extend b h.second.first (left hx)).join ((right hx).join (left hc)))
    exact ⟨h.first.join (h.second.first.join ((left hx).join (left hc))),
      h.first.join (h.second.first.join ((right hx).join (right hc))),step false,step true⟩

end Place

def rule (k : Nat) (labels N table p b s log bound y v x c f g d : Term n) :=
  Formula.imp (.conj (.eq (Env.obj y) (Env.obj v))
    (.conj (agreement y v f g) (Service.Least.verified k labels N table p b s log bound y f x c)))
    (Service.Least.verified k labels N table p b s log bound v g x d)

def family (k : Nat) (labels N table p b s log bound : Term n) : Lift.Family (Place n) n :=
  fun A σ z => rule k labels N table p b s log bound z.src z.dst z.val z.cert
    (val (form (A.substN σ))) (val (form A)) (NumericLift.rebuild A z.dst z.val z.cert)

def fromRule (h : Proof Δ (rule k labels N table p b s log bound y v x c f g d))
    (e : Proof Δ (.eq (Env.obj y) (Env.obj v))) (link : Proof Δ (agreement y v f g))
    (tree : Proof Δ (Nested.tree k N table p b s log bound y f x c))
    (phys : Proof Δ (Ledger.Physical.ok s c)) (read : Proof Δ (TreeCheck.ok labels s c))
    (deep : Proof Δ (Deep.ok c)) : Proof Δ (Service.Least.verified k labels N table p b s log bound v g x d) :=
  h.impElim (.conjIntro e (.conjIntro link (.conjIntro tree (.conjIntro (.conjIntro phys read) deep))))

def swapTag
    (dst : Proof Δ (.eq g f))
    (tree : Proof Δ (Nested.tree k N table p b s log bound v f x (TreeScan.node (Cert.header f x v z) a d)))
    (phys : Proof Δ (Ledger.Physical.ok s (TreeScan.node (Cert.header f x v z) a d)))
    (read : Proof Δ (TreeCheck.ok labels s (TreeScan.node (Cert.header f x v z) a d)))
    (deep : Proof Δ (Deep.ok (TreeScan.node (Cert.header f x v z) a d))) :
    Proof Δ (Service.Least.verified k labels N table p b s log bound v g x (TreeScan.node (Cert.header g x v z) a d)) :=
  .conjIntro (LeastLift.castHead dst (.refl _) tree)
    (.conjIntro (.conjIntro (Seal.Edges.castRoot dst phys) (Ledger.Slots.castRoot dst read))
      (LeastDeep.castRoot dst deep))

end RegularLift

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
