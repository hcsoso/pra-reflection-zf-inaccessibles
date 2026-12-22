import TimeTravelZF.CertificateScanTableResidual
import TimeTravelZF.BoundaryTIProvenanceFrozenSites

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
variable {u : Term n}

def target (e : Index.Key) : Site := e.2.foldl Library.advance (Index.start e.1)

def retained : Aux.Tree → Bool
  | .cut .. | .keep .. | .clash .. | .unpack .. | .split .. | .doubleNeg ..
  | .witness .. | .instanceAt .. => false
  | _ => true

theorem retained_iff (t : Aux.Tree) : retained t = true ↔ Quoted.remaining t := by
  cases t <;> simp [retained,Quoted.remaining]

def leaves (es : List Index.Key) := es.filter (fun e => retained (target e).tree)

def located (u : Term n) (e : Index.Key) :=
  Volume.fromSite (target e) (Read.subject u) (Read.context u)

/-- A finite conjunction, with one premise per remaining address.
The empty list makes no assumption. -/
def absent (u : Term n) : List Index.Key → Formula n
  | [] => .eq .zero .zero
  | e :: es => .conj (located u e).neg (absent u es)

def lookupAbsent {es : List Index.Key} {e : Index.Key}
    (mem : e ∈ es) (h : Proof Δ (absent u es)) : Proof Δ (located u e).neg := by
  match es with
  | [] => exact False.elim (List.not_mem_nil mem)
  | a :: es =>
    by_cases eq : e = a
    · subst a
      exact .conjLeft h
    · exact lookupAbsent ((List.mem_cons.mp mem).resolve_left eq) (.conjRight h)
termination_by structural es

/-- Instance sites need a single clash child. No tower rule is needed here. -/
def base := Index.rule clashRule

open Aux TreeScan.Library
open Aux.Replay.Numeric.Source.Quote (form)
variable {site : Site}

def instAt {A : Aux.F} {t : Aux.Tree} {o m idx : Nat} {Γ : Aux.Ctx}
    (at₀ : ControllerSite.At base Δ u ⟨.instanceAt A idx t,o,m,Γ⟩) :
    Proof Δ (ruleAt TreeScan.Inst.rule base u) := by
  obtain ⟨⟨pos,rfl⟩,checked⟩ := at₀.valid
  simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at checked
  have ea := Encode.ident (Δ := Δ) (form A)
  have eb := (Quoted.instantiate (Δ := Δ) A idx).symmEq
  have yes := Encode.presentAt at₀.same pos eb
  have no := Encode.presentAt at₀.same checked.1.2 (Encode.tag 8 (Encode.tag 10 ea))
  have shape := Encode.one 7 (Encode.join ea (numeralEquation Encode.args idx)) at₀.same
    (Encode.tip eb (Encode.cons (Encode.tag 8 eb) at₀.same))
  exact Quoted.openInstance (at₀.eq.eqTrans shape) (TreeScan.Inst.principalEq _ _ _)
    (TreeScan.Inst.childEq _ _ _) no yes
    (Index.promote (TreeScan.clash .here (presentTail _ yes) (presentHead _ _)))

def siteAt {e : Index.Key} (mem : e ∈ Index.entries)
    (hit : Proof Δ (located u e)) : ControllerSite.At base Δ u (target e) := by
  obtain ⟨j,p⟩ := e
  have valid := Index.readValid mem
  exact ControllerSite.fromPath valid.2 hit (fun edge => Index.accept _ (valid.1.append edge))

def excluded (q : Program 3) (u : Term n) :=
  Formula.conj (Read.accepts q u).neg
    (.conj (ruleAt cutRule q u).neg (.conj (ruleAt clashRule q u).neg
    (.conj (ruleAt unpackRule q u).neg (.conj (ruleAt witnessRule q u).neg
    (.conj (ruleAt splitRule q u).neg (ruleAt TreeScan.Inst.rule q u).neg)))))

def exhaustion (off : Proof Δ (excluded q u)) : Proof Δ (Scan.exhausted q u) :=
  .conjIntro (.impIntro (.impElim (PRA.under _ (.conjLeft off))
    ((Read.detect q u).take (.logical (.premise .zero))))) (.conjRight off)

def eliminate (at₀ : ControllerSite.At base Δ u site)
    (off : Proof Δ (Scan.exhausted base u))
    (more : Quoted.remaining site.tree → Proof Δ .falsum) : Proof Δ .falsum := by
  obtain ⟨tree,o,m,Γ⟩ := site
  have b := Proof.conjRight off
  have c := Proof.conjRight b
  have d := Proof.conjRight c
  have e := Proof.conjRight d
  have f := Proof.conjRight e
  cases tree
  case keep => exact .impElim (.conjLeft off) (ControllerSite.keep at₀)
  case cut => exact .impElim (.conjLeft b) (ControllerSite.cut at₀)
  case clash => exact .impElim (.conjLeft c) (ControllerSite.clash at₀)
  case unpack => exact .impElim (.conjLeft d) (ControllerSite.unpack at₀)
  case witness => exact .impElim (.conjLeft e) (ControllerSite.witness at₀)
  case split => exact .impElim (.conjLeft f) (ControllerSite.split at₀)
  case instanceAt => exact .impElim (.conjRight f) (instAt at₀)
  case doubleNeg => exact False.elim at₀.valid.1
  all_goals exact more trivial

def refuteSite {es : List Index.Key} {e : Index.Key}
    (subset : es ⊆ Index.entries) (mem : e ∈ es)
    (off : Proof Δ (excluded base u))
    (none : Proof Δ (absent u (leaves es)))
    (hit : Proof Δ (located u e)) : Proof Δ .falsum := by
  have atSite := siteAt (subset mem) hit
  refine eliminate atSite (exhaustion off) ?_
  intro leaf
  have key : e ∈ leaves es := List.mem_filter.mpr ⟨mem,(retained_iff _).mpr leaf⟩
  exact .impElim (lookupAbsent key none) hit

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
