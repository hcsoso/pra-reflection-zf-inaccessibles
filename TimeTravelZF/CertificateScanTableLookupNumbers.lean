import TimeTravelZF.CertificateScanTableFiltered
import TimeTravelZF.BoundaryTIProvenanceFrozenTableCoverage
import TimeTravelZF.BoundaryTIProvenanceFrozenResolveNumbers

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

/-- Only the head action matters here. The child will have its own address. -/
def numberKey (s : Site) : Option Key :=
  match s.tree with
  | .witnessN A _ => some (.bind s.gamma A)
  | .instanceN A t _ => some (.applyAt A t)
  | _ => none

def holds (p : Program 3) (u : Term n) : Key → Formula n
  | .bind Γ A => Numeric.Menu.accepts p Γ A (Read.subject u) (Read.context u)
  | .applyAt A t => Numeric.ApplyNumber.accepts A t (Read.subject u) (Read.context u)

def numberHit {s : Site} {key : Key} (h : ControllerSite.At base Δ u s)
    (eq : numberKey s = some key) : Proof Δ (holds base u key) := by
  obtain ⟨t,o,m,Γ⟩ := s
  cases t <;> simp only [numberKey,Option.some.injEq] at eq <;> try contradiction
  case witnessN =>
    subst key
    exact .conjIntro h.same (numberWitness h)
  case instanceN =>
    subst key
    have data := Quoted.numberInstance (Frozen.Registers.terminalAt 0 h trivial)
    have both := Proof.conjRight data
    have pos := Proof.conjRight both
    have present := (mapTwo Lists.member (.refl _) (Proof.conjRight pos).symmEq).eqTrans
      (Proof.conjLeft pos)
    exact .conjIntro (.conjLeft data) (.conjIntro (.conjLeft both) present)

def keysOf (es : List Index.Key) := es.filterMap fun e => numberKey (target e)
def ordinary (es : List Index.Key) := es.filter fun e => (numberKey (target e)).isNone

def noNumbers (p : Program 3) (u : Term n) : List Key → Formula n
  | [] => .eq .zero .zero
  | a :: as => .conj (holds p u a).neg (noNumbers p u as)

def rebuildNumbers (es : List Index.Key) (sub : es ⊆ Index.entries)
    (no : Proof Δ (noNumbers base u (keysOf es)))
    (tail : Proof Δ (absent u (ordinary es))) : Proof Δ (absent u es) := by
  match es with
  | [] => exact .refl _
  | e :: es =>
    have sub' : es ⊆ Index.entries := fun _ h => sub (List.mem_cons_of_mem e h)
    cases eq : numberKey (target e) with
    | none =>
      simp only [keysOf,List.filterMap_cons,eq] at no
      simp only [ordinary,List.filter_cons,eq,Option.isNone_none,ite_true,absent] at tail
      exact .conjIntro (.conjLeft tail) (rebuildNumbers es sub' no (.conjRight tail))
    | some a =>
      simp only [keysOf,List.filterMap_cons,eq,noNumbers] at no
      simp only [ordinary,List.filter_cons,eq,Option.isNone_some,Bool.false_eq_true,ite_false] at tail
      refine .conjIntro (.impIntro ?_) (rebuildNumbers es sub' (.conjRight no) tail)
      exact .impElim (PRA.under _ (.conjLeft no))
        (numberHit (siteAt (sub (List.mem_cons_self ..)) (.logical (.premise .zero))) eq)
termination_by structural es

theorem terminalKind (s : Site) (h : Quoted.remaining s.tree)
    (sets : notSet s.tree = true) (no : (numberKey s).isNone = true) :
    Frozen.Registers.terminalLeaf s.tree := by
  obtain ⟨t,o,m,Γ⟩ := s
  cases t <;> first | exact h | contradiction | simp [numberKey,notSet] at no sets

theorem ordinaryTerminal {es : List Index.Key} {e : Index.Key}
    (mem : e ∈ ordinary (rest (leaves es))) :
    Frozen.Registers.terminalLeaf (target e).tree := by
  have m1 : e ∈ rest (leaves es) ∧ (numberKey (target e)).isNone = true :=
    List.mem_filter.mp mem
  have m2 : e ∈ leaves es ∧ notSet (target e).tree = true := List.mem_filter.mp m1.1
  exact terminalKind _ ((retained_iff _).mp (List.mem_filter.mp m2.1).2) m2.2 m1.2

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
