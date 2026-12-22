import TimeTravelZF.CertificateSessionMinimumSeedProposalStockVisit
import TimeTravelZF.CertificateSessionMinimumContextTableRawStockComplete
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


open Script.Scan Travel.Agreement.ProofTree.Depth
open TreeScan.Travel TreeScan.Travel.Inputs
variable {U : Term n}

def bankSupport :
    Proof [] ((down .bank).support (.var (n := 4) 1) (.var 0)) :=
  .impIntro (Deep.readBank _ _ _)

def downLaw (x u : Term n) :
    Proof [] (.imp (RawLeaf.aligned u) (.imp (truthAt u) (.imp (LedgerDown.branch.active u).neg
      (.imp ((down .down).accepts x) (Formula.eq (registerNode u) x).neg)))) := by
  let Ψ := [Formula.eq (registerNode u) x,(down .down).accepts x,
    (LedgerDown.branch.active u).neg,truthAt u,RawLeaf.aligned u]
  have e : Proof Ψ (.eq (registerNode u) x) := .logical (.premise .zero)
  have a : Proof Ψ ((down .down).accepts x) := .logical (.premise (.succ .zero))
  have no : Proof Ψ (LedgerDown.branch.active u).neg := .logical (.premise (.succ (.succ .zero)))
  have eq : Proof Ψ (RawLeaf.aligned u) := .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
  have c : Proof Ψ (.eq (Read.context u) (TreeScan.ctx x)) :=
    eq.symmEq.eqTrans (mapOne .rightCode (mapOne .rightCode (mapOne .leftCode (mapOne .pred e))))
  have raw := ((down .down).reflect x).take a
  have hit : Proof Ψ (LedgerDown.branch.active u) :=
    (mapThree LedgerDown.key e (.refl _) c).eqTrans
      ((LedgerDown.reflect x (BindSite.node u) (TreeScan.ctx x)).give
        (.conjIntro raw.conjLeft.conjLeft (.conjIntro raw.conjLeft.conjRight raw.conjRight)))
  exact .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (no.impElim hit)))))

namespace Point
variable (c : Point E k u fit L Γ σ W G₁ p)
local notation "τ" => Structural.vector (Structural.reg σ p) y

def negative (j : Branch) (y : Term 2)
    (bound : Slot.formulaPeak (j.active (.var (n := 31) 0)).neg < d)
    (ban : HistoryRow L Γ (W.subst (Input.small p)) G₁ (entry T₀ σ p (j.active (.var 0)).neg)) :
    HistoryRow L Γ (W.subst (Input.small p)) G₁
      (Pattern.form (direct (Structural.vector (Structural.reg σ p) y)) (j.active (.var 0)).neg) := by
  have no := ban.cast (RawLeaf.read (T := T₀) p (.imp (.eq _ _) .falsum) bound c.source)
  rw [scopeBan _ _ _ y] at no
  exact no

def downAt
    (bound : Slot.formulaPeak (LedgerDown.branch.active (.var (n := 31) 0)).neg < d)
    (ban : HistoryRow L Γ (W.subst (Input.small p)) G₁ (entry T₀ σ p (LedgerDown.branch.active (.var 0)).neg))
    (h : Proof Γ ((RawLeaf.down .down).accepts y)) :
    HistoryRow L Γ (W.subst (Input.small p)) G₁
      (Assembly.neg (equals (((T₀).expr (σ 0) (registerNode (.var 0))).subst (Input.small p))
        (target y))) := by
  let f := c.run y (downLaw (.var 1) (.var 0))
  let a := RawLeaf.evaluate (.down .down) c.env (Structural.reg σ p) y h
  exact close (E := E) (k := k) (u := u) (fit := fit) (y := y)
    ((f.apply (c.negative LedgerDown.branch y bound ban)).apply (a.history L))

end Point

end RawLeaf
end Stock
end Joint
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
