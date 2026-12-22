import TimeTravelZF.CertificateSessionMinimumSeedProposalStockAccess
import TimeTravelZF.CertificateSessionMinimumContextTableMenuRawOrdinary
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open TreeScan
open Slot (compiled peak)
open ScannerCode (fixedP)
variable {n : Nat} {Δ : List (Formula n)} {S : Slot n}
variable {x y z : Term n} {p q r : Program 3}
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
set_option pp.maxSteps 180

open FixedLookup
open FixedLookup.NumberGate.LiteralPass (remainingThree)
open FixedLookup.NumberGate (truthAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.Prune (peel)
open FixedBook (full)
open Slot (registerNode registerContext)


open Dynamic.Session.PhysicalLaunch
open ProofPort (Stack statement stack)
open NumberSite.DynamicSite.Callback.MountedMenu (useBatch)
open MinimumFold.Pack (Expressible Frame)
open MinimumFold.Pack.ContextCode (Batch)
open Pattern (Slots)
open Uniform (hypotheses)
open Uniform.Fields.SeedScanner (Engines)
variable {F : Term 2 → Slot 2} {G : Term 2 → Term 2} {w : Term 2} {σ : Slots 2 31}
variable {L : HistoryInduction.Language} {d : Nat}


namespace Joint
open NumberSite.DynamicSite.Callback
open MountedMenu.Exclude (Facts AtBase)
variable {fit : Space d}


open MinimumFold.Pack
open ForEngine.Outer
open Template (HistoryRow)
namespace Stock
attribute [local irreducible] Arithmetic.Certificate.program
variable {T : Slot 2} {A : Formula 31} {Ξ : List (Formula 31)}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric
open MatrixDispatch
open MountedMenu.Raw (Indexed)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template.Standard (Admissible)

inductive RawLeaf where
  | arithmetic (o : Kind)
  | graph (o : GraphOp)
  | gap (o : GapOp)
  | down (o : DownOp)
  | upward
  | supply

namespace RawLeaf
def branch (o : RawLeaf) (k : Nat) : Branch :=
  match o with
  | .arithmetic j => j.branch
  | .graph j => j.branch
  | .gap j => j.branch
  | .down j => j.branch
  | .upward => Upper.branch
  | .supply => Supplier.branch k

theorem mem (o : RawLeaf) (k : Nat) : o.branch k ∈ Indexed.ordinary.entries k := by
  cases o with
  | arithmetic j => exact Indexed.arithmeticMem k j
  | graph j => exact Indexed.graphMem k j
  | gap j => exact Indexed.gapMem k j
  | down j => exact Indexed.downMem k j
  | upward => exact Indexed.upwardMem k
  | supply => exact Indexed.supplyMem k

def condition (o : RawLeaf) (u : Term n) : Formula n :=
  match o with
  | .arithmetic j => j.check (Read.subject u) (BindSite.node u) (Read.context u)
  | .graph j => j.check (Read.subject u) (Read.context u)
  | .gap j => j.check (Read.subject u) (BindSite.node u) (Read.context u)
  | .down j => j.check (Read.subject u) (BindSite.node u) (Read.context u) (BindSite.data u)
  | .upward => Upper.check (Read.subject u) (BindSite.node u) (Read.context u)
  | .supply => Supplier.accepts (Read.subject u) (Read.context u)

def give (o : RawLeaf) (k : Nat) (u : Term n) (h : Proof Δ (o.condition u)) :
    Proof Δ ((o.branch k).active u) := by
  cases o with
  | arithmetic j | graph j | gap j =>
    exact (j.reflect (Read.subject u) (BindSite.node u) (Read.context u)).give h
  | down j =>
    exact (readPair _ _ _ _ _).eqTrans
      ((j.reflect (Read.subject u) (BindSite.node u) (Read.context u) (BindSite.data u)).give h)
  | upward => exact (Upper.reflect (Read.subject u) (BindSite.node u) (Read.context u)).give h
  | supply => exact (Supplier.reflect (Read.subject u) (BindSite.node u) (Read.context u)).give h

def law (o : RawLeaf) (k : Nat) (u : Term n) :
    Proof [] (.imp (o.condition u) ((o.branch k).active u)) :=
  .impIntro (o.give k u (.logical (.premise .zero)))

theorem qf (o : RawLeaf) (u : Term n) : QuantifierFree (o.condition u) := by
  cases o with
  | arithmetic j =>
    cases j
    · exact .conj (.eq _ _) (.conj (.eq _ _) (.conj (.imp (.eq _ _) (.eq _ _)) (.imp (.eq _ _) (.eq _ _))))
    · exact .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
  | graph j =>
    refine .conj (.eq _ _) (.conj (.eq _ _) ?_)
    cases j <;> first | exact .eq _ _ | exact .conj (.eq _ _) (.eq _ _)
  | gap _ | supply => exact .conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))
  | down _ => exact .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))
  | upward => exact .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))

open ClaimCode.Path (fromEnv)

def registers (σ : Slots 2 31) (p : Term n) :=
  direct (fun i => (σ 0 i).subst (Input.small p))

def valid (p : Term n) (v : Admissible hypotheses σ w)
    (src : Proof Δ (ContextCode.source.subst (Input.small p))) :
    Admissible Δ (registers σ p) (w.subst (Input.small p)) := by
  apply directValid
  intro i
  have h := Input.project (v.valid 0 i) p src
  simp only [expression,Formula.subst,Term.subst_binary,Term.subst_one] at h
  exact h

theorem ordinary (p : Term n) (h : QuantifierFree A) :
    Pattern.form (Pattern.replace (Input.small p) σ) A = Pattern.form (registers σ p) A := by
  induction h with
  | falsum | eq => rfl
  | imp _ _ l r => simp only [Pattern.form,l,r]
  | conj _ _ l r => simp only [Pattern.form,l,r]

def read (p : Term n) (h : QuantifierFree A) (fit : Slot.formulaPeak A < T.arity)
    (src : Proof Δ (ContextCode.source.subst (Input.small p))) :
    Proof Δ (.eq (entry T σ p A) (Pattern.form (registers σ p) A)) := by
  have r := Input.project (T.staticForm σ A fit) p src
  simp only [Formula.subst,Pattern.substForm,ordinary p h] at r
  exact r.symmEq

variable {G₀ : Term n}

def deny (o : RawLeaf) (k : Nat) (p : Term n) (v : Admissible hypotheses σ w)
    (src : Proof Δ (ContextCode.source.subst (Input.small p)))
    (ctx : Proof Δ (envOk (w.subst (Input.small p)) G₀))
    (bound : Slot.formulaPeak ((o.branch k).active (.var (n := 31) 0)).neg < T.arity)
    (ban : HistoryRow L Δ (w.subst (Input.small p)) G₀
      (entry T σ p ((o.branch k).active (.var 0)).neg))
    (yes : HistoryRow L Δ (w.subst (Input.small p)) G₀
      (Pattern.form (registers σ p) (o.condition (.var 0)))) :
    HistoryRow L Δ (w.subst (Input.small p)) G₀ bottom := by
  have rule := Template.Standard.applyFixed (valid p v src) (fromEnv ctx) (o.law k (.var 0))
  have no := ban.cast (read p (.imp (.eq _ _) .falsum) bound src)
  exact no.apply ((rule.history L).apply yes)

def reject (o : RawLeaf) (k : Nat) (p : Term n) (v : Admissible hypotheses σ w)
    (src : Proof Δ (ContextCode.source.subst (Input.small p)))
    (ctx : Proof Δ (envOk (w.subst (Input.small p)) G₀))
    (bound : Slot.formulaPeak ((o.branch k).active (.var (n := 31) 0)).neg < T.arity)
    (fits : Slot.formulaPeak (o.condition (.var (n := 31) 0)) < T.arity)
    (ban : HistoryRow L Δ (w.subst (Input.small p)) G₀
      (entry T σ p ((o.branch k).active (.var 0)).neg))
    (yes : HistoryRow L Δ (w.subst (Input.small p)) G₀
      (entry T σ p (o.condition (.var 0)))) :
    HistoryRow L Δ (w.subst (Input.small p)) G₀ bottom :=
  o.deny k p v src ctx bound ban (yes.cast (read p (o.qf _) fits src))

end RawLeaf
end Stock
end Joint
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
