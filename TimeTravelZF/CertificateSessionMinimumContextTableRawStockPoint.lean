import TimeTravelZF.CertificateSessionMinimumSeedProposalStockVisit
import TimeTravelZF.CertificateSessionMinimumContextTableRawStockReceiptVisit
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



variable {E k u fit} {p : Term 2}

structure Point (E : Engines) (k : Nat) (u : Term 2) (fit : Space d)
    (L : HistoryInduction.Language) (Γ : List (Formula 2)) (σ : Slots 2 31) (W G₁ p : Term 2) where
  valid : Admissible hypotheses σ W
  source : Proof Γ (ContextCode.source.subst (Input.small p))
  env : Proof Γ (envOk (W.subst (Input.small p)) G₁)
  launch : HistoryRow L Γ (W.subst (Input.small p)) G₁
    (entry (ForEngine.frame E k d (TreeSyntax.guard u)) σ p (Bridge.source (scannerAt fit) (.var 0)))
  truth : HistoryRow L Γ (W.subst (Input.small p)) G₁ (entry (ForEngine.frame E k d (TreeSyntax.guard u)) σ p (truthAt (.var 0)))

namespace Point
variable (c : Point E k u fit L Γ σ W G₁ p)
local notation "τ" => Structural.vector (Structural.reg σ p) y

def register : Proof Γ (expression (W.subst (Input.small p)) (Structural.reg σ p)) := by
  have h := Input.project (c.valid.valid 0 0) p c.source
  simp only [expression,Formula.subst,Term.subst_binary,Term.subst_one] at h
  exact h

def run (y : Term 2) {A : Formula 4} (law : Proof [] (.imp (aligned (.var 0)) (.imp (truthAt (.var 0)) A))) :
    HistoryRow L Γ (W.subst (Input.small p)) G₁
      (Pattern.form (direct (Structural.vector (Structural.reg σ p) y)) A) := by
  have s := c.launch
  have t := c.truth
  rw [Structural.scopeSource _ _ _ _ y] at s
  rw [scopeTruth _ _ _ y] at t
  let S := Rename.slot (Input.small p) T₀
  have r := Input.project (c.valid.valid 0 0) p c.source
  simp only [expression,Formula.subst,Term.subst_binary,Term.subst_one] at r
  let vs := directValid (Structural.valid y r)
  let ok := Structural.projected (Γ := Γ) E k u p (d := d)
  let env := fromEnv c.env
  let e := ((extract S (scannerAt fit) (.var (n := 4) 0)).run ok vs env).history L
  let a := (e.apply s).cast (S.staticForm (direct (Structural.vector (Structural.reg σ p) y)) (aligned (.var 0))
    (Nat.lt_of_lt_of_le (by decide : Slot.formulaPeak (aligned (.var (n := 4) 0)) < 4) fit.wide)).symmEq
  let b := t.cast (S.staticForm (direct (Structural.vector (Structural.reg σ p) y)) (truthAt (.var 0))
    (Nat.lt_of_lt_of_le (by decide : Slot.formulaPeak (truthAt (.var (n := 4) 0)) < 4) fit.wide)).symmEq
  exact (((Template.Standard.applyFixed vs env law).history L).apply a).apply b

def close (h : HistoryRow L Γ (W.subst (Input.small p)) G₁ (Pattern.form (direct τ)
    (Formula.eq (registerNode (.var 0)) (.var 1)).neg)) :
    HistoryRow L Γ (W.subst (Input.small p)) G₁
      (Assembly.neg (equals (((T₀).expr (σ 0) (registerNode (.var 0))).subst (Input.small p))
        (target y))) := by
  have gt := fit.wide
  rw [Structural.scopeNode _ _ _ y]
  let S := Rename.slot (Input.small p) T₀
  exact h.cast (Template.pairMove 3 (Template.pairMove 1 (S.staticTerm τ (registerNode (.var 0))
    (Nat.lt_of_lt_of_le (by decide : Slot.termPeak (registerNode (.var (n := 4) 0)) < 4) gt))
    (.refl _)) (.refl _))

variable {P : Program 1}

def arithmetic (j : MatrixDispatch.Kind)
    (bound : Slot.formulaPeak (j.branch.active (.var (n := 31) 0)).neg < d)
    (ban : HistoryRow L Γ (W.subst (Input.small p)) G₁ (entry (ForEngine.frame E k d (TreeSyntax.guard u)) σ p (j.branch.active (.var 0)).neg))
    (h : Proof Γ ((RawLeaf.arithmetic j).accepts y))
    (a : Proof Γ (Receipt.marked (Receipt.tag j) P y)) :
    HistoryRow L Γ (W.subst (Input.small p)) G₁
      (Assembly.neg (equals (((T₀).expr (σ 0) (registerNode (.var 0))).subst (Input.small p))
        (target y))) :=
  let f := c.run y (Receipt.checked j P (.var 1) (.var 0))
  miss E k u fit (.arithmetic j) p c.valid c.source c.env bound c.launch ban h
    (f.apply ((Receipt.evaluate _ P c.env (Structural.reg σ p) y a).history L))

def nonzero (a : Proof Γ (Receipt.marked .nonzero P y)) :
    HistoryRow L Γ (W.subst (Input.small p)) G₁
      (Assembly.neg (equals (((T₀).expr (σ 0) (registerNode (.var 0))).subst (Input.small p))
        (target y))) :=
  let f := c.run y (Receipt.clash P (.var 1) (.var 0))
  close (E := E) (k := k) (u := u) (fit := fit) (y := y)
    (f.apply ((Receipt.evaluate _ P c.env (Structural.reg σ p) y a).history L))

def plain (o : RawLeaf)
    (bound : Slot.formulaPeak ((o.branch k).active (.var (n := 31) 0)).neg < d)
    (ban : HistoryRow L Γ (W.subst (Input.small p)) G₁ (entry (ForEngine.frame E k d (TreeSyntax.guard u)) σ p ((o.branch k).active (.var 0)).neg))
    (h : Proof Γ (o.accepts y)) (triv : Proof [] (o.support (.var (n := 4) 1) (.var 0))) :
    HistoryRow L Γ (W.subst (Input.small p)) G₁
      (Assembly.neg (equals (((T₀).expr (σ 0) (registerNode (.var 0))).subst (Input.small p))
        (target y))) :=
  miss E k u fit o p c.valid c.source c.env bound c.launch ban h
    ((Template.Standard.applyFixed (directValid (Structural.valid y c.register)) (fromEnv c.env) triv).history L)

end Point

end RawLeaf
end Stock
end Joint
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
