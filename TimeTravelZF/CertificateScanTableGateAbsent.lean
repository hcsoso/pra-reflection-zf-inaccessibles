import TimeTravelZF.CertificateScanTableGateArithmetic
import TimeTravelZF.BoundaryTIProvenanceFrozenCombined

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {i j x y z : Term n}
set_option maxHeartbeats 600000
set_option pp.maxSteps 330

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.UnaryRead (gateResult evaluate live)
open Script.Scan
variable {q : Program 3} {g : Term n}

open Dynamic.Session.Prune (branch negative)
open Inaccessible.Induction.Transfer.Index (legacy)
variable {a b outer : Program 3}

open Inaccessible.Induction.Transfer
open Inaccessible.Induction.Provenance
open Inaccessible.Theory.Compile.TowerReplay (rules)
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer (ControllerSite.At)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection (Replay.headPair Replay.inputs Replay.data)
namespace FixedLookup
variable {u : Term n} {k : Nat}

open SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.Blocked (numberWitness)
open Numeric.Menu (Key)
open FixedBook (full)

open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Grid Lowering

namespace NumberGate
variable {p t : Program 2} {a : Key}


open SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table
open Inaccessible.Induction.Transfer.Funded (Model)
open Dynamic.Session.Prune (others)
variable {sites : List (Aux.F × Aux.Num)} {M : Model} {init : Program 1} {send : Program 3}


variable {book : Inaccessible.Induction.Transfer.Book}
variable {rest scanner : Program 3}
open Frozen.Registers (Listed)
open Blocked

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TreeScan.Travel.Agreement.ProofTree.Depth
open Numeric.ArithmeticLeaf (Action indexKey decodeKey decode_key)

theorem truthAtSub {m : Nat} (σ : Fin n → Term m) (u : Term n) :
    (truthAt u).subst σ = truthAt (u.subst σ) := by
  (subst_formulas truthAt Truth.checked Replay.inputs Replay.data Replay.evidence
    Read.context fst snd)
  all_goals rfl

theorem conditionSub {m : Nat} (σ : Fin n → Term m) (e : Index.Key) (u : Term n) :
    (finalCondition e u).subst σ = finalCondition e (u.subst σ) := by
  unfold finalCondition
  split <;> simp only [truthAtSub,off,Formula.neg,Formula.subst,Term.subst_unary,Term.subst_one]

def arithmeticCost (e : Index.Key) :=
  Slot.formulaPeak (arithmeticLaw e (.var (n := 1) 0))

def arithmeticWidth : List Index.Key → Nat
  | [] => 0
  | e :: es => max (arithmeticCost e) (arithmeticWidth es)

def arithmeticRule {e : Index.Key} (mem : e ∈ arithmeticOnly lastSites)
    (cap : arithmeticCost e < slot.arity) (u : Term n) :
    Procedure slot Δ (arithmeticLaw e u) := by
  let σ : Fin 1 → Term n := Fin.cases u Fin.elim0
  have h : Procedure slot Δ ((arithmeticLaw e (.var (n := 1) 0)).subst σ) :=
    .fixed σ (arithmeticProof mem _) cap
  simp only [arithmeticLaw,conditionSub,Formula.neg,Formula.subst,located,Volume.fromSite,code,
    Library.Encode.raw,val,TreeScan.ctx,TreeScan.fields,hd,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,subjectSub,contextSub,Term.subst] at h
  exact h

def arithmeticAbsent (gt : 3 < slot.arity) (paths : arithCovered p)
    (es : List Index.Key) (sub : es ⊆ arithmeticOnly lastSites)
    (cap : arithmeticWidth es < slot.arity)
    (checked : Procedure slot Δ (truthAt u)) (miss : Procedure slot Δ (off p u)) :
    Procedure slot Δ (absent u es) := by
  match es with
  | [] => exact .small gt (.refl _)
  | e :: es =>
    have proof := arithmeticRule (Δ := Δ) (sub (List.mem_cons_self ..))
      (Nat.lt_of_le_of_lt (Nat.le_max_left _ (arithmeticWidth es)) cap) u
    refine join gt (proof.impElim ?_) (arithmeticAbsent gt paths es
      (fun _ m => sub (List.mem_cons_of_mem e m))
      (Nat.lt_of_le_of_lt (Nat.le_max_right (arithmeticCost e) _) cap) checked miss)
    unfold finalCondition
    cases eq : arithmeticTest (target e).gamma (target e).tree with
    | none => exact checked
    | some t =>
      have mem : e ∈ lastSites := (List.mem_filter.mp (sub (List.mem_cons_self ..))).1
      exact (paths mem eq).subgate gt miss
termination_by structural es

end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
