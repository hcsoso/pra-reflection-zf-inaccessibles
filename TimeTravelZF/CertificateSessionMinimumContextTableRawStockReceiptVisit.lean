import TimeTravelZF.CertificateSessionMinimumSeedProposalStockVisit
import TimeTravelZF.CertificateSessionMinimumContextTableRawStockReceiptLaw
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
open PathFold.Packed
open ClaimCode.Path (fromEnv)
open SourceProgram.Checked.AllowanceRead (target)
open Structural (reg vector)
open ContextCode.Loop (X)
attribute [local irreducible] TreeScan.scan

variable (E : Engines) (k : Nat) (u : Term 2) (fit : Space d)
local notation "T₀" => ForEngine.frame E k d (TreeSyntax.guard u)
variable {Γ : List (Formula 2)} {W G₁ y : Term 2}


variable {g : Term 3}
local notation "B" => input E k (TreeSyntax.guard u) fit σ w g Ξ
local notation "τ" => Structural.vector (Structural.reg σ X) y

theorem scopeTruth (S : Slot 2) (σ : Slots 2 31) (p y : Term 2) :
    entry S σ p (truthAt (.var 0)) =
    (Rename.slot (Input.small p) S).form (direct (Structural.vector (Structural.reg σ p) y))
      (truthAt (.var 0)) := by
  rw [entry,Rename.subForm]
  rfl

theorem withTruth (y : Term 2) (v : Admissible hypotheses σ w)
    (rows : Rows E k (TreeSyntax.guard u) fit σ w g Ξ L)
    {A : Formula 4}
    (law : Proof [] (.imp (aligned (.var 0)) (.imp (truthAt (.var 0)) A))) :
    Nonempty (HistoryRow L (B).plan.ambient ((B).plan.loop.size X) ((B).plan.loop.env X)
      (Pattern.form (direct (Structural.vector (Structural.reg σ X) y)) A)) := by
  have h : Proof (B).plan.ambient ((B).plan.loop.needs X) := .logical (.premise (.succ .zero))
  rw [(B).needs X] at h
  obtain ⟨s⟩ := rows (Bridge.source (scannerAt fit) (.var 0))
    (List.mem_append_left _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  obtain ⟨t⟩ := rows (truthAt (.var 0)) (List.mem_append_left _ (List.Mem.tail _ (List.Mem.head _)))
  rw [(B).sizeAt X,(B).stackAt X] at s t ⊢
  rw [Structural.scopeSource _ _ _ _ y] at s
  rw [scopeTruth _ _ _ y] at t
  let S := Rename.slot (Input.small X) T₀
  have r := Input.project (v.valid 0 0) X h.conjLeft
  simp only [expression,Formula.subst,Term.subst_binary,Term.subst_one] at r
  let vs := directValid (Structural.valid y r)
  let ok := Structural.projected (Γ := (B).plan.ambient) E k u X (d := d)
  let env := fromEnv h.conjRight
  let e := ((extract S (scannerAt fit) (.var (n := 4) 0)).run ok vs env).history L
  let a := (e.apply s).cast (S.staticForm (direct (Structural.vector (Structural.reg σ X) y)) (aligned (.var 0))
    (Nat.lt_of_lt_of_le (by decide : Slot.formulaPeak (aligned (.var (n := 4) 0)) < 4) fit.wide)).symmEq
  let b := t.cast (S.staticForm (direct (Structural.vector (Structural.reg σ X) y)) (truthAt (.var 0))
    (Nat.lt_of_lt_of_le (by decide : Slot.formulaPeak (truthAt (.var (n := 4) 0)) < 4) fit.wide)).symmEq
  exact ⟨(((Template.Standard.applyFixed vs env law).history L).apply a).apply b⟩

namespace Receipt
variable {P : Program 1}

theorem applyAt {j : Kind} {A : Formula 4} (v : Admissible hypotheses σ w)
    (rows : Rows E k (TreeSyntax.guard u) fit σ w g Ξ L)
    (law : Proof [] (.imp (RawLeaf.aligned (.var 0)) (.imp (truthAt (.var 0)) (.imp (marked j P (.var 1)) A))))
    (a : Proof (B).plan.ambient (marked j P y)) :
    Nonempty (HistoryRow L (B).plan.ambient ((B).plan.loop.size X) ((B).plan.loop.env X)
      (Pattern.form (direct τ) A)) := by
  obtain ⟨p⟩ := withTruth E k u fit y v rows law
  have h : Proof (B).plan.ambient ((B).plan.loop.needs X) := .logical (.premise (.succ .zero))
  rw [(B).needs X] at h
  rw [(B).sizeAt X,(B).stackAt X] at p ⊢
  exact ⟨p.apply ((evaluate j P h.conjRight (Structural.reg σ X) y a).history L)⟩

theorem arithmeticAt (j : MatrixDispatch.Kind) (v : Admissible hypotheses σ w)
    (rows : Rows E k (TreeSyntax.guard u) fit σ w g Ξ L)
    (mem : (j.branch.active (.var 0)).neg ∈ Ξ)
    (bound : Slot.formulaPeak (j.branch.active (.var (n := 31) 0)).neg < d)
    (h : Proof (B).plan.ambient ((arithmetic j).accepts y))
    (a : Proof (B).plan.ambient (marked (tag j) P y)) :
    Nonempty (HistoryRow L (B).plan.ambient ((B).plan.loop.size X) ((B).plan.loop.env X) ((B).plan.missAt y)) := by
  obtain ⟨f⟩ := applyAt E k u fit v rows (checked j P (.var 1) (.var 0)) a
  exact visit E k u fit (arithmetic j) v rows mem bound h f

theorem nonzeroAt (v : Admissible hypotheses σ w)
    (rows : Rows E k (TreeSyntax.guard u) fit σ w g Ξ L)
    (a : Proof (B).plan.ambient (marked .nonzero P y)) :
    Nonempty (HistoryRow L (B).plan.ambient ((B).plan.loop.size X) ((B).plan.loop.env X) ((B).plan.missAt y)) := by
  obtain ⟨f⟩ := applyAt E k u fit v rows (clash P (.var 1) (.var 0)) a
  rw [Layout.missAt,Input.plan,Input.atSmall]
  change Nonempty (HistoryRow L (B).plan.ambient ((B).plan.loop.size X) ((B).plan.loop.env X)
    (Assembly.neg (equals (((T₀).expr (σ 0) (registerNode (.var 0))).subst (Input.small X)) (target y))))
  rw [Structural.scopeNode _ _ _ y]
  let S := Rename.slot (Input.small X) T₀
  exact ⟨f.cast (Template.pairMove 3 (Template.pairMove 1 (S.staticTerm τ (registerNode (.var 0))
    (Nat.lt_of_lt_of_le (by decide : Slot.termPeak (registerNode (.var (n := 4) 0)) < 4) fit.wide))
    (.refl _)) (.refl _))⟩

end Receipt

end RawLeaf
end Stock
end Joint
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
