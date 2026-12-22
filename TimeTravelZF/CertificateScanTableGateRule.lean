import TimeTravelZF.CertificateScanTableGatePaths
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

def lastSites := ordinary finalSites
def arithmeticOnly (es : List Index.Key) := es.filter fun e => (testOf (target e)).isNone

theorem registered {e : Index.Key} (h : e ∈ lastSites) : e ∈ Index.entries :=
  finalSubset (List.mem_filter.mp h).1

theorem terminal {e : Index.Key} (h : e ∈ lastSites) :
    Frozen.Registers.terminal (target e).tree := by
  have rem := ordinaryTerminal (es := Index.entries) h
  generalize (target e).tree = t at rem ⊢
  cases t <;> first | exact rem | exact False.elim rem

def gateLaw (e : Index.Key) (p : Program 2) (u : Term n) :=
  Formula.imp (off p u) (located u e).neg

def gateProof {e : Index.Key} (mem : e ∈ lastSites) (eq : testOf (target e) = some p)
    (u : Term n) : Proof [] (gateLaw e p u) := by
  refine .impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero))) ?_))
  exact quotedHit (Frozen.Registers.terminalAt 0
    (siteAt (registered mem) (.logical (.premise .zero))) (terminal mem)) eq

def cost (e : Index.Key) :=
  match testOf (target e) with
  | none => 0
  | some p => Slot.formulaPeak (gateLaw e p (.var (n := 1) 0))

def neededWidth : List Index.Key → Nat
  | [] => 0
  | e :: es => max (cost e) (neededWidth es)

def gateRule {e : Index.Key} (mem : e ∈ lastSites) (eq : testOf (target e) = some p)
    (cap : cost e < slot.arity) (u : Term n) : Procedure slot Δ (gateLaw e p u) := by
  have bound : Slot.formulaPeak (gateLaw e p (.var (n := 1) 0)) < slot.arity := by
    simpa only [cost,eq] using cap
  let σ : Fin 1 → Term n := Fin.cases u Fin.elim0
  have h : Procedure slot Δ ((gateLaw e p (.var (n := 1) 0)).subst σ) :=
    .fixed σ (gateProof mem eq _) bound
  simp only [gateLaw,off,Formula.neg,Formula.subst,located,Volume.fromSite,code,
    Library.Encode.raw,val,TreeScan.ctx,TreeScan.fields,hd,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst_one,subjectSub,contextSub,Term.subst] at h
  exact h

def covered (p : Program 2) :=
  ∀ {e : Index.Key} {t : Program 2}, e ∈ lastSites → testOf (target e) = some t → Part t p

open Blocked.Complete (stock)
def installed (root : Entry (Volume.sites book) M k init (Numeric.LeastLeaf.chain k rest) scanner)
    (cat : M.catalogue = Volume.bodies book) : covered (stock root).entry.key := by
  intro e t h eq
  obtain ⟨j,path⟩ := e
  have ok := Index.readValid (registered h)
  exact testedPart root cat (.fixed ok.1) ok.2 eq

end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
