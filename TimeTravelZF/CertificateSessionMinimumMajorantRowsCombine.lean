import TimeTravelZF.CertificateSessionMinimumMajorantRowsSub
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

open Arithmetic.Certificate.Majorant.GateTest (eight)

def input (k : Nat) (A : Aux.F) : Fin 8 → Term 4 :=
  let g := Term.var (n := 4) 0
  let t := Term.var (n := 4) 3
  let N := (header g).budget
  let z := keyAt t
  let x := valueAt k N (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))
  let c := Shelf.returnedTree k N (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))
  let trees := certificates A (note z) x c (savedXs z) (savedTrees (snd (snd (localData t))) z)
  eight g (.var 1) (.var 2) t (Minimum.question A)
    (Minimum.contextAt A (hd (Env.nums (Annotation.frame (note z))))) (formulas A) trees

attribute [local irreducible] Arithmetic.Certificate.term

theorem eightSmall {x y z v q c f r : Aux.F → Term 4}
    (u : Small x) (j : Small y) (l : Small z) (s : Small v) (a : Small q) (b : Small c)
    (e : Small f) (w : Small r) (i : Fin 8) :
    Small (fun A => eight (x A) (y A) (z A) (v A) (q A) (c A) (f A) (r A) i) :=
  Fin.cases u (Fin.cases j (Fin.cases l (Fin.cases s (Fin.cases a (Fin.cases b (Fin.cases e
    (Fin.cases w (fun i => Fin.elim0 i)))))))) i

theorem inputSmall (k : Nat) (i : Fin 8) : Small (fun A => input k A i) := by
  let g := Term.var (n := 4) 0
  let t := Term.var (n := 4) 3
  let N := (header g).budget
  let z := keyAt t
  let x := valueAt k N (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))
  let c := Shelf.returnedTree k N (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))
  let j := hd (Env.nums (Annotation.frame (note z)))
  have h : Small (fun A => Minimum.contextAt A j) :=
    (Equal.binary .nodeCode (.refl GateTest.receiver) (.binary (Lists.transform Minimum.entryCode)
      (.fixed (.refl (Term.unary Lists.indices j))) (.refl GateTest.parameters))).src
  have f : Small (fun A => formulas (n := 4) A) :=
    Below.generated (Produces.bin .nodeCode Produces.goal
      (.bin .nodeCode (.bin .nodeCode (.fixed (.numeral 8)) Produces.goal) (.fixed .zero)))
  have a : Small (fun A => Minimum.question (n := 4) A) := Below.generated Produces.question
  have b := Below.generated (Produces.certs (note z) x c (savedXs z) (savedTrees (snd (snd (localData t))) z))
  apply eightSmall (x := fun _ => g) (y := fun _ => .var 1) (z := fun _ => .var 2) (v := fun _ => t)
    (q := fun A => Minimum.question A) (c := fun A => Minimum.contextAt A j)
    (f := fun A => formulas A)
    (r := fun A => certificates A (note z) x c (savedXs z) (savedTrees (snd (snd (localData t))) z))
    (.constant _) (.constant _) (.constant _) (.constant _) a h f b i

theorem useLaw {X Y : Aux.F → Formula n} (h : Der (fun A => .imp (X A) (Y A))) (p : Der X) :
    Der Y := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨u,hu⟩ := p
  have hy := (Below.rawHead (p := q) hq).second
  have z : Below (fun A => Coding.node 3 (Coding.node (Arithmetic.Certificate.formula (X A))
      (Arithmetic.Certificate.formula (Y A)))) := hy
  exact ⟨fun A => (q A).impElim (u A),Below.annotate (Γ := fun _ => [])
    (.constant _) z.second.second 2 (hq.join hu)⟩

def branchLaw (part : Nat → Term 4 → Term 4 → Term 4 → Term 4 → Term 4 → Term 4 → Formula 4)
    (k : Nat) (A : Aux.F) :=
  let σ := input k A
  Formula.imp (.conj (prepared k (σ 0) (σ 1) (σ 2) (σ 3)) (premise (σ 4) (σ 5) (σ 3)))
    (part k (σ 0) (σ 1) (σ 2) (σ 3) (σ 6) (σ 7))

theorem proofFromParts (k : Nat) (hr : Der (branchLaw regularPart k))
    (hv : Der (branchLaw vaultPart k)) :
    ∃ p : ∀ A, Proof [] (law k A Term.var), Below (fun A => Arithmetic.Certificate.arithmetic (p A)) := by
  have p : Proof [] (schema k Term.var) :=
    assembleProof k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)
  have s := Der.fixed (σ := input k) p (inputSmall k)
  simp only [schemaSub] at s
  exact useLaw (useLaw (X := branchLaw regularPart k)
    (Y := fun A => .imp (branchLaw vaultPart k A) (law k A Term.var)) s hr) hv

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
