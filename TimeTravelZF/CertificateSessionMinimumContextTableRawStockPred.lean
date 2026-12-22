import TimeTravelZF.CertificateSessionMinimumSeedProposalStockVisit
import TimeTravelZF.CertificateSessionMinimumContextTableRawStockSide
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


def refuteGap (o : GapOp) (k : Nat) {x u : Term n}
    (e : Proof Δ (.eq (registerNode u) x)) (c : Proof Δ (.eq (Read.context u) (TreeScan.ctx x)))
    (no : Proof Δ (((gap o).branch k).active u).neg) (a : Proof Δ ((gap o).accepts x))
    (b : Proof Δ ((gap o).frame x u)) : Proof Δ .falsum :=
  no.impElim ((mapThree ((gap o).branch k).key e (.refl (BindSite.node u)) c).eqTrans
    ((gap o).onNode k x u a b))

def splitLaw (k : Nat) (x u : Term n) :
    Proof [] (.imp (RawLeaf.aligned u) (.imp (truthAt u)
      (.imp (((gap .zero).branch k).active u).neg (.imp (((gap .pred).branch k).active u).neg
        (.imp ((gap .zero).accepts x) (.imp ((gap .pred).accepts x)
          (Formula.eq (registerNode u) x).neg)))))) := by
  let Ψ := [Formula.eq (registerNode u) x, (gap .pred).accepts x, (gap .zero).accepts x,
    (((gap .pred).branch k).active u).neg, (((gap .zero).branch k).active u).neg,
    truthAt u, RawLeaf.aligned u]
  have e : Proof Ψ (.eq (registerNode u) x) := .logical (.premise .zero)
  have a : Proof Ψ ((gap .pred).accepts x) := .logical (.premise (.succ .zero))
  have b : Proof Ψ ((gap .zero).accepts x) := .logical (.premise (.succ (.succ .zero)))
  have hn : Proof Ψ (((gap .pred).branch k).active u).neg :=
    .logical (.premise (.succ (.succ (.succ .zero))))
  have hz : Proof Ψ (((gap .zero).branch k).active u).neg :=
    .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
  have eq : Proof Ψ (RawLeaf.aligned u) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have c : Proof Ψ (.eq (Read.context u) (TreeScan.ctx x)) :=
    eq.symmEq.eqTrans (mapOne .rightCode (mapOne .rightCode (mapOne .leftCode (mapOne .pred e))))
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_))))))
  refine Orient.split (Formula.eq (Number.val (BindSite.node u) (MatrixDispatch.Kind.arg x)) .zero) ?_ ?_
  · exact refuteGap .zero k (PRA.under _ e) (PRA.under _ c)
      (PRA.under _ hz) (PRA.under _ b) (Numerical.zero assumeEq)
  · exact refuteGap .pred k (PRA.under _ e) (PRA.under _ c)
      (PRA.under _ hn) (PRA.under _ a) (Numerical.pred (.logical (.premise .zero)))

namespace Point
variable (c : Point E k u fit L Γ σ W G₁ p)
local notation "τ" => Structural.vector (Structural.reg σ p) y

def casesAt
    (bound0 : Slot.formulaPeak (((gap .zero).branch k).active (.var (n := 31) 0)).neg < d)
    (ban0 : HistoryRow L Γ (W.subst (Input.small p)) G₁ (entry T₀ σ p (((gap .zero).branch k).active (.var 0)).neg))
    (h0 : Proof Γ ((gap .zero).accepts y))
    (bound1 : Slot.formulaPeak (((gap .pred).branch k).active (.var (n := 31) 0)).neg < d)
    (ban1 : HistoryRow L Γ (W.subst (Input.small p)) G₁ (entry T₀ σ p (((gap .pred).branch k).active (.var 0)).neg))
    (h1 : Proof Γ ((gap .pred).accepts y)) :
    HistoryRow L Γ (W.subst (Input.small p)) G₁
      (Assembly.neg (equals (((T₀).expr (σ 0) (registerNode (.var 0))).subst (Input.small p))
        (target y))) := by
  let f := c.run y (splitLaw k (.var 1) (.var 0))
  let g := (f.apply (c.negative ((gap .zero).branch k) y bound0 ban0)).apply
    (c.negative ((gap .pred).branch k) y bound1 ban1)
  let a := RawLeaf.evaluate (.gap .zero) c.env (Structural.reg σ p) y h0
  let b := RawLeaf.evaluate (.gap .pred) c.env (Structural.reg σ p) y h1
  exact close (E := E) (k := k) (u := u) (fit := fit) (y := y)
    ((g.apply (a.history L)).apply (b.history L))

end Point

end RawLeaf
end Stock
end Joint
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
