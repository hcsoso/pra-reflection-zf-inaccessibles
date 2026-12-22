import TimeTravelZF.CertificateScanTableGateStock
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

def arithmeticHit {s : Site} (h : Quoted.At k Δ u s)
    (eq : arithmeticTest s.gamma s.tree = some p) :
    Proof Δ (.eq (.unary (Numeric.Menu.gate p) u) .one) := by
  obtain ⟨t,o,m,Γ⟩ := s
  cases t <;> simp only [arithmeticTest,Option.some.injEq] at eq <;> try contradiction
  case calculate a b e =>
    subst p
    exact (Numeric.Menu.gateEq _ _).eqTrans
      ((Action.detect (.computeEq a b) Γ e _ _).give (.conjIntro h.eq h.same.symmEq))
  case rowEq a b i e =>
    subst p
    exact (Numeric.Menu.gateEq _ _).eqTrans
      ((Action.detect (.row a b i) Γ e _ _).give (.conjIntro h.eq h.same.symmEq))

def nonzeroHit {s : Site} (h : Quoted.At k Δ u s) (rem : Frozen.Registers.terminalLeaf s.tree)
    (ordinaryOff : (testOf s).isNone = true) (arithOff : arithmeticTest s.gamma s.tree = none)
    (checked : Proof Δ (truthAt u)) : Proof Δ .falsum := by
  obtain ⟨t,o,m,Γ⟩ := s
  cases t <;> try contradiction
  case nonzero a e =>
    let t := snd (snd u)
    exact Library.Eval.impossible
      (Truth.equations (w := fst (Replay.data t)) (ctx := Read.context u)
        (xs := snd (Replay.inputs t)) (cs := fst (Replay.evidence t)) (Γ := Γ) checked h.same)
      (t := a) (e := e) (o := o) (m := m) h.valid.2
  all_goals exact False.elim rem

def finalCondition (e : Index.Key) (u : Term n) :=
  match arithmeticTest (target e).gamma (target e).tree with
  | none => truthAt u
  | some p => off p u

def arithmeticLaw (e : Index.Key) (u : Term n) :=
  Formula.imp (finalCondition e u) (located u e).neg

def arithmeticProof {e : Index.Key} (mem : e ∈ arithmeticOnly lastSites)
    (u : Term n) : Proof [] (arithmeticLaw e u) := by
  have pair : e ∈ lastSites ∧ (testOf (target e)).isNone = true := List.mem_filter.mp mem
  refine .impIntro (.impIntro ?_)
  have atSite := Frozen.Registers.terminalAt 0
    (siteAt (registered pair.1) (Δ := [located u e,finalCondition e u]) (u := u)
      (.logical (.premise .zero))) (terminal pair.1)
  have old : Proof [located u e,finalCondition e u] (finalCondition e u) :=
    .logical (.premise (.succ .zero))
  cases eq : arithmeticTest (target e).gamma (target e).tree with
  | some key =>
    conv at old => arg 2; unfold finalCondition; rw [eq]
    exact .impElim old (arithmeticHit atSite eq)
  | none =>
    conv at old => arg 2; unfold finalCondition; rw [eq]
    exact nonzeroHit atSite (ordinaryTerminal (es := Index.entries) pair.1) pair.2 eq old

end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
