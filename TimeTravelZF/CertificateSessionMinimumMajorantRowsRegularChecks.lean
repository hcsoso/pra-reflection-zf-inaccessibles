import TimeTravelZF.CertificateSessionMinimumMajorantRowsRegularBind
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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection

open ObjectWalk
open Track.Batch (changeRight images)
variable {j₀ : Nat}

def absent {X : Formula n} {q : Nat} (tag : Proof Δ (.eq (hd g) (.numeral j₀))) (ne : j₀ ≠ q) :
    Proof Δ (.imp (.eq (hd g) (.numeral q)) X) :=
  .impIntro (.absurd (.impElim (Anchor.distinct j₀ q ne) ((PRA.under _ tag.symmEq).eqTrans assumeEq)))

def terminal (tag : Proof Δ (.eq (hd g) (.numeral j₀))) (lt : j₀ < 9) :
    Proof Δ (Cert.terminalTag g) :=
  .conjIntro (absent tag (by omega)) (.conjIntro (absent tag (by omega)) (absent tag (by omega)))

def keep (j₀ : Nat) (f g : Term n) : Formula n :=
  if j₀ ≤ 4 then .eq f g else if j₀ = 5 then .eq (rhs f) (rhs g) else .eq g g

def archiveCheck (tag : Proof Δ (.eq (hd g) (.numeral j₀)))
    (fields : Proof Δ (keep j₀ f g)) (eq : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (tree : Proof Δ (Nested.tree k N table p b s log bound y f x c))
    (old : Proof Δ (Ledger.Physical.ok s c)) : Proof Δ (Ledger.Physical.atFrame s v g) := by
  by_cases le : j₀ ≤ 4
  · have e : Proof Δ (.eq f g) := by simpa [keep,le] using fields
    have root := Proof.conjLeft (Head.read (Parametric.relabel (.refl _) e (.refl _) tree) old)
    exact Ledger.Physical.reindex (mapTwo getDefault eq (.refl _)) (mapTwo getDefault eq (.refl _)) root
  exact .conjIntro (absent tag (by omega)) (.conjIntro (absent tag (by omega)) (absent tag (by omega)))

def labelCheck (tag : Proof Δ (.eq (hd g) (.numeral j₀)))
    (fields : Proof Δ (keep j₀ f g)) (eq : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (link : Proof Δ (agreement y v f g)) (same : Proof Δ (compatible f g))
    (tree : Proof Δ (Nested.tree k N table p b s log bound y f x c))
    (old : Proof Δ (TreeCheck.ok labels s c)) : Proof Δ (Facts.entry labels s v g x) := by
  by_cases le : j₀ ≤ 4
  · have e : Proof Δ (.eq f g) := by simpa [keep,le] using fields
    have root := Proof.conjLeft (Unary.readTree (Parametric.relabel (.refl _) e (.refl _) tree) old)
    have l := mapTwo getDefault eq (Proof.refl (lhs g))
    have r := mapTwo getDefault eq (Proof.refl (rhs g))
    have h := mapTwo getDefault eq (Proof.refl (tl g))
    have rest := Proof.conjRight root
    have more := Proof.conjRight rest
    refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_)
      (.conjIntro (.impIntro ?_) (absent tag (by omega)))))
    · exact Facts.changeEq (PRA.under _ l) (PRA.under _ r)
        (.impElim (PRA.under _ (.conjLeft root)) assumeEq)
    · have hit := Proof.impElim (PRA.under (.eq (hd g) (.numeral 1)) (Proof.conjLeft rest)) assumeEq
      exact .conjIntro (Ledger.Slots.shiftBound (PRA.under _ r) (.conjLeft hit))
        (Facts.changeMember (PRA.under _ l) (PRA.under _ r) (.conjRight hit))
    · have hit := Proof.impElim (PRA.under (.eq (hd g) (.numeral 3)) (Proof.conjLeft more)) assumeEq
      exact .conjIntro (Ledger.Slots.shiftBound (PRA.under _ h) (.conjLeft hit))
        ((Proof.conjLeft (reflex s (PRA.under _ h))).symmEq.eqTrans (.conjRight hit))
    · have hit := Proof.impElim (PRA.under (.eq (hd g) (.numeral 4))
        (Proof.conjLeft (Proof.conjRight more))) assumeEq
      exact .conjIntro (Ledger.Slots.shiftBound (PRA.under _ h) (.conjLeft hit))
        (moveTag (reflex s (PRA.under _ h)) (.conjRight hit))
  refine .conjIntro (absent tag (by omega)) (.conjIntro (absent tag (by omega))
    (.conjIntro (absent tag (by omega)) (.conjIntro (absent tag (by omega)) ?_)))
  by_cases row : j₀ = 5
  · have e : Proof Δ (.eq (rhs f) (rhs g)) := by simpa [keep,row] using fields
    have root := Proof.conjRight (Proof.conjRight (Proof.conjLeft (Unary.readTree tree old)))
    have before := (Proof.conjLeft (Links.weak same)).eqTrans tag
    rw [row] at before
    have hit := Proof.impElim (Proof.conjRight (Proof.conjRight root)) before
    exact .impIntro (PRA.under _ (Subject.change (mapTwo getDefault eq e) (.refl _)
      (tailEqOf (tailEqOf link)) hit))
  exact absent tag row

end RegularLift

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
