import TimeTravelZF.CertificateSessionMinimumCapacityGate
import TimeTravelZF.CertificateBranchItemSub
import TimeTravelZF.BoundaryTISeedRows
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows.Size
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
open Arithmetic.Certificate.Parameter
open Depth.Ledger
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (syncSaved)
open Annotation (counter)
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Slot.MinimumSize

def shape (k : Nat) (τ : Fin 8 → Term n) :=
  let g := τ 0
  let v := τ 1
  let table := τ 2
  let t := τ 3
  let N := (header g).budget
  let dst := Generate.decode v
  let z := keyAt t
  let x := valueAt k N (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))
  let w := Annotation.frame (note z)
  let ns := Env.nums w
  let gate := Formula.conj (.eq (Shelf.source z) (τ 4)) (.conj (.eq (fst w) (.numeral 2))
    (.conj (.eq ns (TreeScan.push (hd ns) (tl ns))) (.eq (savedCtx z) (τ 5))))
  Formula.imp (itemOutput k g v table t) (.imp gate
    (ArithmeticSeed.rows k N table dst.log dst.board (fst (papers t)) (snd (papers t)) (fst (localData t))
      (Minimum.Reply.base w) (τ 6) (Service.Least.replies x (savedXs z)) (τ 7)))

def params (k : Nat) (A : Aux.F) : Fin 8 → Term 4 :=
  let t : Term 4 := .var 3
  let N := (header (.var 0 : Term 4)).budget
  let z := keyAt t
  let x := valueAt k N (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))
  let c := Shelf.returnedTree k N (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))
  let w := Annotation.frame (note z)
  let trees := Service.Least.certificates A (note z) x c (savedXs z) (savedTrees (snd (snd (localData t))) z)
  Fin.cases (.var 0) (Fin.cases (.var 1) (Fin.cases (.var 2) (Fin.cases (.var 3)
    (Fin.cases (Minimum.question A) (Fin.cases (Minimum.contextAt A (hd (Env.nums w)))
      (Fin.cases (Service.Least.formulas A) (Fin.cases trees Fin.elim0)))))))

theorem openRows (k : Nat) (τ : Fin 8 → Term n) :
    (shape k Term.var).subst τ = shape k τ := by
  simp only [shape,Formula.subst,outputSub,Term.subst]
  (subst_formulas ArithmeticSeed.rows Shelf.valid Tail.checks Deep.aligned Vault.checked
    Service.Least.replies Minimum.Reply.base keyAt Shelf.source savedCtx savedXs valueAt Annotation.frame note papers localData)
  all_goals simp only [Generate.decode,History.header,fst,snd,Term.subst_unary,Term.subst]
  all_goals rfl

private theorem prependCost {m : Nat} {t u : Term 4} {a b : Fin m → Term 4}
    (h : cost t = cost u) (e : ∀ i, cost (a i) = cost (b i)) :
    ∀ i, cost (Fin.cases t a i) = cost (Fin.cases u b i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ i => exact e i

theorem paramCost (k : Nat) (A B : Aux.F) :
    ∀ i, cost (params k A i) = cost (params k B i) := by
  unfold params
  refine prependCost rfl (prependCost rfl (prependCost rfl (prependCost rfl ?_)))
  refine prependCost (questionCost A B) (prependCost (contextCost A B _) ?_)
  exact prependCost (listCost A B) (prependCost (certCost A B _ _ _ _ _) (fun i => Fin.elim0 i))

def rowPeak (k : Nat) :=
  max (Slot.formulaPeak (shape k Term.var))
    (Slot.maximum (fun i => cost (params k (.roof 0) i)))


end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows.Size
