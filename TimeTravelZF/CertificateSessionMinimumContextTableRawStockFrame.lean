import TimeTravelZF.CertificateSessionMinimumContextTableRawStockLeaf
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterStructuralFrame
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
open Inaccessible.Deduction.Permanent.Merge.Reserve History
open TreeScan.Travel TreeScan.Travel.Agreement TreeScan.Travel.Agreement.ProofTree
open TreeScan.Travel.Agreement.ProofTree.Depth
open Script.Scan
open TreeScan.Library
open MatrixDispatch.Kind (arg)
open TreeScan.Travel.Inputs
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf
open Fresh.Dispatch
open Ledger Numeric.ArithmeticLeaf
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
set_option maxHeartbeats 1200000
attribute [local irreducible] TreeScan.scan

def frame (o : RawLeaf) (x u : Term n) : Formula n :=
  let y := BindSite.node u
  match o with
  | .arithmetic j => j.good x y (TreeScan.ctx x)
  | .gap j => Deep.ok (j.cert x y)
  | .down j => Deep.ok (j.cert x y (TreeScan.ctx x) (BindSite.data u))
  | .upward => Internal.lower (Upper.high x y) (.unary .succ (Upper.low x y))
  | .graph _ | .supply => .eq .one .one

def shape (tag : Nat) (x a : Term n) :=
  Formula.conj (.eq x (Internal.Stock.cellTerm .zero (tagTerm tag (arg x)) (TreeScan.ctx x) .zero .zero))
    (Travel.mem (TreeScan.ctx x) (Exit.neg a))

def raw (o : RawLeaf) (x : Term n) : Formula n :=
  match o with
  | .arithmetic j => shape j.tag x (j.offered x)
  | .graph j => j.check x (TreeScan.ctx x)
  | .gap j => shape j.tag x (j.offered x)
  | .down j => .conj (shape j.tag x (j.offered x))
      (.conj (Travel.mem (TreeScan.ctx x) (j.premise x)) (Travel.mem (TreeScan.ctx x) (j.subject x)))
  | .upward => .conj (shape 25 x (Upper.offered x)) (Travel.mem (TreeScan.ctx x) (Upper.top x))
  | .supply => Supplier.accepts x (TreeScan.ctx x)

theorem plain (o : RawLeaf) (x : Term n) : QuantifierFree (o.raw x) := by
  cases o with
  | arithmetic _ | gap _ => exact .conj (.eq _ _) (.eq _ _)
  | graph j =>
    refine .conj (.eq _ _) (.conj (.eq _ _) ?_)
    cases j <;> first | exact .eq _ _ | exact .conj (.eq _ _) (.eq _ _)
  | down _ => exact .conj (.conj (.eq _ _) (.eq _ _)) (.conj (.eq _ _) (.eq _ _))
  | upward => exact .conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _)
  | supply => exact .conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))

def code (o : RawLeaf) : Program 3 := Test.code (o.raw (.var 0))
def accepts (o : RawLeaf) (x : Term n) := Formula.eq (.ternary o.code x .zero .zero) .one

open GraphOp (src dst mid last)
theorem rawSub (o : RawLeaf) (x : Term n) :
    (o.raw (.var 0)).subst (Generate.triple x .zero .zero) = o.raw x := by
  cases o <;> try (rename_i j; cases j)
  all_goals
    simp only [raw,shape,Kind.tag,Kind.offered,Kind.left,Kind.right,Kind.index,
      GraphOp.check,GraphOp.good,GraphOp.tag,GraphOp.offered,src,dst,mid,GraphOp.last,
      GapOp.tag,GapOp.offered,GapOp.a₀,GapOp.b₀,GapOp.gapPair,GapOp.predPair,
      Calc.zeroTest,Calc.nextVar0,DownOp.tag,DownOp.offered,DownOp.subject,DownOp.target,
      DownOp.premise,Depth.Row.below,Depth.Row.atZero,Depth.Row.var0,Depth.Row.supply,
      Upper.top,Upper.offered,Supplier.accepts,Supplier.offeredRow,
      arg,Travel.mem,Internal.Stock.cellTerm,TreeScan.push,Term.subst_one,Term.subst,tagTerm,
      tl,hd,joinCode,Exit.neg,TreeScan.instr,TreeScan.fields,TreeScan.ctx,fst,snd,Travel.pair,
      plus,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,numberSubst] <;> rfl

def reflect (o : RawLeaf) (x : Term n) :
    Test.Reflects (Generate.triple x .zero .zero) o.code (o.raw x) := by
  have h := Test.correct (Generate.triple x .zero .zero) (o.plain (.var 0))
  rw [rawSub] at h
  exact h

def onNode (o : RawLeaf) (k : Nat) (x u : Term n)
    (a : Proof Δ (o.accepts x)) (b : Proof Δ (o.frame x u)) :
    Proof Δ (.eq (.ternary (o.branch k).key x (BindSite.node u)
      ((o.branch k).packet (TreeScan.ctx x) (BindSite.data u))) .one) := by
  have h := (o.reflect x).take a
  cases o with
  | arithmetic j | gap j =>
    exact (j.reflect x (BindSite.node u) (TreeScan.ctx x)).give
      (.conjIntro h.conjLeft (.conjIntro h.conjRight b))
  | graph j => exact (j.reflect x (BindSite.node u) (TreeScan.ctx x)).give h
  | down j =>
    exact (readPair _ _ _ _ _).eqTrans
      ((j.reflect x (BindSite.node u) (TreeScan.ctx x) (BindSite.data u)).give
        (.conjIntro h.conjLeft.conjLeft (.conjIntro h.conjLeft.conjRight
          (.conjIntro h.conjRight.conjLeft (.conjIntro h.conjRight.conjRight b)))))
  | upward =>
    exact (Upper.reflect x (BindSite.node u) (TreeScan.ctx x)).give
      (.conjIntro h.conjLeft.conjLeft (.conjIntro h.conjLeft.conjRight (.conjIntro h.conjRight b)))
  | supply => exact (Supplier.reflect x (BindSite.node u) (TreeScan.ctx x)).give h

end RawLeaf
end Stock
end Joint
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
