import TimeTravelZF.CertificateSessionMinimumSeedProposalStockVisit
import TimeTravelZF.CertificateSessionMinimumContextTableRawStockDownPoint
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

inductive Side where
  | up | make | read

namespace Side
open MatrixDispatch.Kind (arg)
open GraphOp (src dst mid)
open GapOp (a₀ b₀)
def leaf : Side → RawLeaf
  | .up => .upward
  | .make => .gap .make
  | .read => .gap .read

def needed (j : Side) (x : Term n) :=
  Travel.mem (TreeScan.ctx x) (match j with
    | .up => joinCode 7 (GraphOp.last x) (mid x)
    | .make => joinCode 7 (a₀ x) (b₀ x)
    | .read => tagTerm 11 (Calc.gapBody (a₀ x) (b₀ x)))

def key (j : Side) : Program 3 := Test.code (needed j (.var 0))
def marked (j : Side) (x : Term n) := Formula.eq (.ternary (key j) x .zero .zero) .one

def reflects (j : Side) (x : Term n) :
    Test.Reflects (Uniform.Fields.SeedScanner.Safe.args3 x .zero .zero) (key j) (needed j x) := by
  have free : QuantifierFree (needed j (.var (n := 3) 0)) := .eq _ _
  have h := Test.correct (Uniform.Fields.SeedScanner.Safe.args3 x .zero .zero) free
  have e : (needed j (.var 0)).subst (Uniform.Fields.SeedScanner.Safe.args3 x .zero .zero) = needed j x := by
    cases j <;> simp only [needed,Travel.mem,TreeScan.ctx,TreeScan.fields,TreeScan.instr,
      arg,GraphOp.last,mid,dst,a₀,b₀,Calc.gapBody,Calc.nextVar0,hd,tl,fst,snd,joinCode,tagTerm,
      Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
      Pattern.substNum,Term.subst] <;> rfl
  rw [e] at h
  exact h

def checked (j : Side) (x u : Term n) :
    Proof [] (.imp (RawLeaf.aligned u) (.imp (truthAt u) (.imp (marked j x)
      (j.leaf.support x u)))) := by
  let Ψ := [Formula.eq (registerNode u) x,marked j x,truthAt u,RawLeaf.aligned u]
  have a : Proof Ψ (RawLeaf.aligned u) := .logical (.premise (.succ (.succ (.succ .zero))))
  have t : Proof Ψ (truthAt u) := .logical (.premise (.succ (.succ .zero)))
  have h : Proof Ψ (marked j x) := .logical (.premise (.succ .zero))
  have b := (reflects j x).take h
  have v := Receipt.truth a t (x := x) assumeEq
  refine .impIntro (.impIntro (.impIntro (.impIntro ?_)))
  cases j with
  | up =>
    exact TreeScan.replaceBound (Number.level _ _ _).symmEq (mapOne .succ (Number.level _ _ _).symmEq)
      (Numerical.less v b)
  | make => exact Numerical.gap (Numerical.less v b)
  | read => exact Numerical.read v b

def evaluate (j : Side) (env : Proof Γ (envOk W G₁)) (U X : Term 2)
    (h : Proof Γ (marked j X)) :
    Template.Row Γ W G₁ (Pattern.form (direct (Structural.vector U X)) (marked j (.var 1))) := by
  let τ := Structural.vector U X
  let r := Uniform.Fields.SeedScanner.Quote.compile (key j) env (Uniform.Fields.SeedScanner.Safe.args3 X .zero .zero)
  have s := (mapOne Target.numerals h).eqTrans (Structural.numeral τ true)
  refine r.row.cast (Template.pairMove 1 ?_ s)
  exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode Uniform.Fields.SeedScanner.Quote.quoteZero (mapTwo .nodeCode Uniform.Fields.SeedScanner.Quote.quoteZero (.refl _))))))


end Side

namespace Point
variable (c : Point E k u fit L Γ σ W G₁ p)
local notation "τ" => Structural.vector (Structural.reg σ p) y

def side (j : Side)
    (bound : Slot.formulaPeak ((j.leaf.branch k).active (.var (n := 31) 0)).neg < d)
    (ban : HistoryRow L Γ (W.subst (Input.small p)) G₁ (entry T₀ σ p ((j.leaf.branch k).active (.var 0)).neg))
    (h : Proof Γ (j.leaf.accepts y)) (a : Proof Γ (j.needed y)) :
    HistoryRow L Γ (W.subst (Input.small p)) G₁
      (Assembly.neg (equals (((T₀).expr (σ 0) (registerNode (.var 0))).subst (Input.small p))
        (target y))) := by
  let f := c.run y (j.checked (.var 1) (.var 0))
  let t := j.evaluate c.env (Structural.reg σ p) y ((j.reflects y).give a)
  exact miss E k u fit j.leaf p c.valid c.source c.env bound c.launch ban h (f.apply (t.history L))

end Point

end RawLeaf
end Stock
end Joint
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
