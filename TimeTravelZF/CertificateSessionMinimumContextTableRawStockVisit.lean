import TimeTravelZF.CertificateSessionMinimumSeedProposalStockVisit
import TimeTravelZF.CertificateSessionMinimumContextTableRawStockDerive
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

namespace RawLeaf
open ClaimCode.Path (fromEnv)
open SourceProgram.Checked.AllowanceRead (target)
open Structural (reg vector)
open ContextCode.Loop (X)
attribute [local irreducible] TreeScan.scan

variable (E : Engines) (k : Nat) (u : Term 2) (fit : Space d)
local notation "T₀" => ForEngine.frame E k d (TreeSyntax.guard u)
variable {Γ : List (Formula 2)} {W G₁ y : Term 2}

def necessary (o : RawLeaf) (σ : Slots 2 31) (p y : Term 2) :=
  Pattern.form (direct (Structural.vector (Structural.reg σ p) y)) (o.support (.var 1) (.var 0))

theorem scopeBan (j : Branch) (σ : Slots 2 31) (p y : Term 2) :
    Pattern.form (registers σ p) (j.active (.var 0)).neg =
    Pattern.form (direct (Structural.vector (Structural.reg σ p) y)) (j.active (.var 0)).neg := by
  rcases j with ⟨a,b,r⟩
  cases r <;> rfl

def miss (o : RawLeaf) (p : Term 2) (v : Admissible hypotheses σ W)
    (src : Proof Γ (ContextCode.source.subst (Input.small p)))
    (env : Proof Γ (envOk (W.subst (Input.small p)) G₁))
    (bound : Slot.formulaPeak ((o.branch k).active (.var (n := 31) 0)).neg < d)
    (launch : HistoryRow L Γ (W.subst (Input.small p)) G₁
      (entry T₀ σ p (Bridge.source (scannerAt fit) (.var 0))))
    (ban : HistoryRow L Γ (W.subst (Input.small p)) G₁
      (entry T₀ σ p ((o.branch k).active (.var 0)).neg))
    (h : Proof Γ (o.accepts y))
    (f : HistoryRow L Γ (W.subst (Input.small p)) G₁ (o.necessary σ p y)) :
    HistoryRow L Γ (W.subst (Input.small p)) G₁
      (Assembly.neg (equals (((T₀).expr (σ 0) (registerNode (.var 0))).subst (Input.small p))
        (target y))) := by
  have ok := Structural.projected (Γ := Γ) E k u p (d := d)
  have r := Input.project (v.valid 0 0) p src
  simp only [expression,Formula.subst,Term.subst_binary,Term.subst_one] at r
  have no := ban.cast (read (T := T₀) p (.imp (.eq _ _) .falsum) bound src)
  rw [scopeBan _ _ _ y] at no
  rw [Structural.scopeSource _ _ _ _ y] at launch
  rw [Structural.scopeNode _ _ _ y]
  exact o.derive k fit.wide ok env r launch no h f

variable {g : Term 3}
local notation "B" => input E k (TreeSyntax.guard u) fit σ w g Ξ

theorem visit (o : RawLeaf) (v : Admissible hypotheses σ w)
    (rows : Rows E k (TreeSyntax.guard u) fit σ w g Ξ L)
    (mem : ((o.branch k).active (.var 0)).neg ∈ Ξ)
    (bound : Slot.formulaPeak ((o.branch k).active (.var (n := 31) 0)).neg < d)
    (h : Proof (B).plan.ambient (o.accepts y))
    (f : HistoryRow L (B).plan.ambient ((B).plan.loop.size X) ((B).plan.loop.env X) (o.necessary σ X y)) :
    Nonempty (HistoryRow L (B).plan.ambient ((B).plan.loop.size X) ((B).plan.loop.env X) ((B).plan.missAt y)) := by
  have needs : Proof (B).plan.ambient ((B).plan.loop.needs X) := .logical (.premise (.succ .zero))
  rw [(B).needs X] at needs
  obtain ⟨launch⟩ := rows (Bridge.source (scannerAt fit) (.var 0))
    (List.mem_append_left _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  obtain ⟨ban⟩ := rows _ (List.mem_append_right _ (List.mem_append_right _ mem))
  rw [(B).sizeAt X,(B).stackAt X] at launch ban f ⊢
  rw [Layout.missAt,Input.plan,Input.atSmall]
  exact ⟨miss E k u fit o X v needs.conjLeft needs.conjRight bound launch ban h f⟩

theorem plainVisit (o : RawLeaf) (v : Admissible hypotheses σ w)
    (rows : Rows E k (TreeSyntax.guard u) fit σ w g Ξ L)
    (mem : ((o.branch k).active (.var 0)).neg ∈ Ξ)
    (bound : Slot.formulaPeak ((o.branch k).active (.var (n := 31) 0)).neg < d)
    (h : Proof (B).plan.ambient (o.accepts y))
    (triv : Proof [] (o.support (.var (n := 4) 1) (.var 0))) :
    Nonempty (HistoryRow L (B).plan.ambient ((B).plan.loop.size X) ((B).plan.loop.env X) ((B).plan.missAt y)) := by
  refine visit E k u fit o v rows mem bound h ?_
  have needs : Proof (B).plan.ambient ((B).plan.loop.needs X) := .logical (.premise (.succ .zero))
  rw [(B).needs X] at needs
  rw [(B).sizeAt X,(B).stackAt X]
  have r := Input.project (v.valid 0 0) X needs.conjLeft
  simp only [expression,Formula.subst,Term.subst_binary,Term.subst_one] at r
  exact (Template.Standard.applyFixed (directValid (Structural.valid y r)) (fromEnv needs.conjRight) triv).history L

def graphSupport (j : GraphOp) : Proof [] ((graph j).support (.var (n := 4) 1) (.var 0)) :=
  .impIntro (.refl _)
def supplySupport : Proof [] (supply.support (.var (n := 4) 1) (.var 0)) :=
  .impIntro (.refl _)

end RawLeaf
end Stock
end Joint
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
