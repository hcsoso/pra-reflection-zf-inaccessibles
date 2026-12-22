import TimeTravelZF.CertificateSessionMinimumMajorantRowsRegularChecks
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

open Track.Batch (refAt changeRight)
open ObjectWalk

def moves (s y c f g : Term n) :=
  let z := fst (Cert.pointer c)
  let t := tagTerm 8 (Links.sourceF (refAt z))
  let m := Track.Batch.images z
  Formula.imp (Joint.valid t f s m (Env.obj y)) (Joint.valid t g s m (Env.obj y))

def transfer (e : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (link : Proof Δ (agreement y v f g)) (same : Proof Δ (compatible f g))
    (tests : Proof Δ (moves s y c f g))
    (old : Proof Δ (Nested.tree k N table p b s log bound y f x c))
    (small : Proof Δ (Cert.terminalTag g)) :
    Proof Δ (Nested.tree k N table p b s log bound v g x
      (TreeScan.node (Cert.header g x v (Cert.pointer c)) .zero .zero)) := by
  let P : Formula n := Formula.eq (hd g) (.numeral 8)
  have tag : Proof (P :: Δ) P := assumeEq
  have src := Nested.take (PRA.under P (Parametric.active old))
  have before := (PRA.under P (Proof.conjLeft (Links.weak same))).eqTrans tag
  have prior := Proof.impElim (ByTable.take (Proof.conjLeft src)) before
  have body := Proof.conjRight (Proof.conjRight (Proof.conjRight prior))
  have whole := changeRight (tagShape before).symmEq (ObjectWalk.Reverse.negate body)
  have moved := Joint.neg (changeRight (tagShape tag) (.impElim (PRA.under P tests) whole))
  have row := ByTable.give (.impIntro
    (TableLift.changeBody (PRA.under P same) (PRA.under P link) tag prior moved))
  have base := mapTwo .pairCode (Proof.refl N) (mapTwo .pairCode (Proof.refl table)
    (mapTwo .pairCode (Proof.refl s) (mapTwo .pairCode (Proof.refl log)
      (mapTwo .pairCode (Proof.refl v) e.symmEq))))
  exact LeastLift.leaf (Nested.give (.conjIntro ((mapTwo ByTable.testAt (.refl _) base).eqTrans row)
    (.impIntro (.impElim (.conjRight src) before)))) small

def leafSchema (j₀ k : Nat) (labels N table p b s log bound y v x c f g : Term n) :=
  Formula.imp (.eq (hd g) (.numeral j₀)) (.imp (keep j₀ f g)
    (.imp (compatible g f) (.imp (moves s y c f g)
      (rule k labels N table p b s log bound y v x c f g
        (TreeScan.node (Cert.header g x v (Cert.pointer c)) .zero .zero)))))

def leafSchemaProof (j₀ : Nat) (lt : j₀ < 9) (k : Nat) (labels N table p b s log bound y v x c f g : Term n) :
    Proof [] (leafSchema j₀ k labels N table p b s log bound y v x c f g) := by
  refine introduce5 (fun {Γ} tag fields rev tests info => ?_)
  have eq := Proof.conjLeft info
  have link := Proof.conjLeft (Proof.conjRight info)
  have h := Proof.conjRight (Proof.conjRight info)
  have tree := Proof.conjLeft h
  have both := Proof.conjRight h
  have edges := Proof.conjLeft both
  have same := Signature.reverse rev
  have stop := terminal tag lt
  have phys := archiveCheck tag fields eq tree (.conjLeft edges)
  have read := labelCheck tag fields eq link same tree (.conjRight edges)
  have root := LeastDeep.entry link same tree (Proof.conjRight both)
  exact .conjIntro (transfer eq link same tests tree stop)
    (.conjIntro (.conjIntro (Ledger.Physical.terminal stop phys) (TreeCheck.terminal stop read))
      (Deep.make _ _ (.conjIntro root (.conjIntro (absent tag (by omega))
        (.conjIntro (absent tag (by omega)) (absent tag (by omega)))))))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8200000 in
theorem leafSchemaSub (j₀ k : Nat) (σ : Fin 14 → Term n) :
    (leafSchema j₀ k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13)).subst σ =
      leafSchema j₀ k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) (σ 10) (σ 11) (σ 12) (σ 13) := by
  unfold leafSchema keep
  split <;> try split
  all_goals (subst_formulas rule moves compatible)
  all_goals simp only [Term.subst]
  all_goals rfl

end RegularLift

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
