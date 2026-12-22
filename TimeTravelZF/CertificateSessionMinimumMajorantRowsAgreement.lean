import TimeTravelZF.CertificateSessionMinimumMajorantRowsPair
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
variable {r u d v a b : Term n}

def permit (a r u d v : Term n) :=
  Formula.conj (Internal.lower r a)
    (.conj (Internal.lower (.unary .leftCode u) r)
      (.conj (.eq (Rename.depth u r) d) (.eq (.unary .rightCode u) v)))

def go (src : Bool) (a b r u d v : Term n) :=
  Formula.imp (permit a r u d v) (.eq (Library.Partial.Walk.entry src a r u) b)

def room (h : Proof Δ (permit a r u d v)) : Rename.Room Δ a r u :=
  ⟨h.conjLeft,h.conjRight.conjLeft⟩

def smaller (h : Proof Δ (permit a r u d v)) (lt : Proof Δ (Internal.lower a (.unary .succ b))) :
    Proof Δ (permit b r u d v) :=
  .conjIntro ((room h).below lt).fits h.conjRight

def deeper (h : Proof Δ (permit a r u d v)) (lt : Proof Δ (Internal.lower a (.unary .succ b))) :
    Proof Δ (permit b (.unary .pred r) u (.unary .succ d) v) :=
  let R := room h
  let B := R.bind lt
  .conjIntro B.fits (.conjIntro B.cap (.conjIntro
    ((R.deeper lt).eqTrans (mapOne .succ h.conjRight.conjRight.conjLeft))
    h.conjRight.conjRight.conjRight))

def here {X : Formula n} : Proof (X :: Δ) X := .logical (.premise .zero)
def prior {X Y : Formula n} : Proof (X :: Y :: Δ) Y := .logical (.premise (.succ .zero))
def earlier {X Y Z : Formula n} : Proof (X :: Y :: Z :: Δ) Z :=
  .logical (.premise (.succ (.succ .zero)))

def pass8 (src : Bool) (a b r u d v : Term n) : Proof []
    (.imp (go src a b r u d v)
      (go src (tagTerm 8 a) (tagTerm 8 b) r u d v)) := by
  refine .impIntro (.impIntro ?_)
  have h : Proof [permit (tagTerm 8 a) r u d v, go src a b r u d v]
      (permit (tagTerm 8 a) r u d v) := here
  exact (Library.Partial.Walk.at8 src _ _ _ (room h)).eqTrans
    (mapTwo .nodeCode (.refl _) (Proof.impElim prior (smaller h (bodySmaller _ _))))

def pass10 (src : Bool) (a b r u d v : Term n) : Proof []
    (.imp (go src a b r u d v)
      (go src (tagTerm 10 a) (tagTerm 10 b) r u d v)) := by
  refine .impIntro (.impIntro ?_)
  have h : Proof [permit (tagTerm 10 a) r u d v, go src a b r u d v]
      (permit (tagTerm 10 a) r u d v) := here
  exact (Library.Partial.Walk.at10 src _ _ _ (room h)).eqTrans
    (mapTwo .nodeCode (.refl _) (Proof.impElim prior (smaller h (bodySmaller _ _))))

def pass11 (src : Bool) (a b r u d v : Term n) : Proof []
    (.imp (go src a b (.unary .pred r) u (.unary .succ d) v)
      (go src (tagTerm 11 a) (tagTerm 11 b) r u d v)) := by
  refine .impIntro (.impIntro ?_)
  have h : Proof [permit (tagTerm 11 a) r u d v, go src a b (.unary .pred r) u (.unary .succ d) v]
      (permit (tagTerm 11 a) r u d v) := here
  exact (Library.Partial.Walk.at11 src _ _ _ (room h)).eqTrans
    (mapTwo .nodeCode (.refl _) (Proof.impElim prior (deeper h (bodySmaller _ _))))


def pass9 (src : Bool) (a b c e r u d v : Term n) : Proof []
    (.imp (go src a b r u d v) (.imp (go src c e r u d v)
      (go src (joinCode 9 a c) (joinCode 9 b e) r u d v))) := by
  refine .impIntro (.impIntro (.impIntro ?_))
  have h : Proof [permit (joinCode 9 a c) r u d v,go src c e r u d v,go src a b r u d v]
      (permit (joinCode 9 a c) r u d v) := here
  exact (Library.Partial.Walk.at9 src _ _ _ _ (room h)).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode
      (Proof.impElim earlier (smaller h (leftSmaller _ _ _)))
      (Proof.impElim prior (smaller h (rightSmaller _ _ _)))))

def beginRule (src : Bool) (a b v : Term n) :
    Proof [] (.imp (go src a b a (Rename.key a v) .zero v) (.eq (.binary (Library.Partial.Walk.run src) a v) b)) := by
  refine .impIntro ?_
  have R := Rename.initial (Δ := [go src a b a (Rename.key a v) .zero v]) a v
  have T := Library.Partial.Walk.beginAt (Δ := [go src a b a (Rename.key a v) .zero v]) a v
  exact (Library.Partial.Walk.start src a v).eqTrans (Proof.impElim here
    (.conjIntro R.fits (.conjIntro R.cap (.conjIntro T.depth T.param))))

def changeRule (src : Bool) (a b c r u d v : Term n) :
    Proof [] (.imp (.eq a b) (.imp (go src b c r u d v) (go src a c r u d v))) := by
  refine .impIntro (.impIntro (.impIntro ?_))
  have h : Proof [permit a r u d v,go src b c r u d v,.eq a b] (permit a r u d v) := here
  exact (Library.Partial.Walk.change src _ _ earlier).eqTrans (Proof.impElim prior
    (.conjIntro ((room h).change earlier).fits h.conjRight))


end AgreementCost
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
