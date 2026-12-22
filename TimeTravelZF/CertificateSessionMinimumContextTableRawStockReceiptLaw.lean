import TimeTravelZF.CertificateSessionMinimumContextTableRawStockReceipt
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
open Uniform.Fields.SeedScanner
open Template (Row pairMove)
open Structural (vector)
variable {W G₁ U X : Term 2} {Γ : List (Formula 2)} {q : Program 3}
attribute [local irreducible] TreeScan.scan


open TreeScan.Travel TreeScan.Travel.Inputs Script.Scan
open Travel.Agreement.ProofTree.Depth
namespace Receipt
variable {u : Term n}

def extra (j : Kind) (x : Term n) :=
  match j with
  | .row => Travel.mem (TreeScan.ctx x) (MatrixDispatch.Kind.previous x)
  | _ => Formula.eq .one .one

def predicate (j : Kind) (P : Program 1) (x : Term n) :=
  Formula.conj (found j (.unary P x) x) (extra j x)

theorem plain (j : Kind) (P : Program 1) (x : Term n) : QuantifierFree (predicate j P x) := by
  cases j <;> exact .conj (.imp (.eq _ _) .falsum) (.eq _ _)

def key (j : Kind) (P : Program 1) : Program 3 := Test.code (predicate j P (.var 0))
def marked (j : Kind) (P : Program 1) (x : Term n) := Formula.eq (.ternary (key j P) x .zero .zero) .one

theorem sub (j : Kind) (P : Program 1) (x : Term n) :
    (predicate j P (.var 0)).subst (Safe.args3 x .zero .zero) = predicate j P x := by
  cases j <;> simp only [predicate,extra,found,Inputs.passes,Inputs.bad,Travel.mem,TreeScan.ctx,
    MatrixDispatch.Kind.previous,MatrixDispatch.Kind.left,MatrixDispatch.Kind.index,
    MatrixDispatch.Kind.arg,TreeScan.instr,TreeScan.fields,hd,tl,fst,snd,joinCode,tagTerm,
    Formula.neg,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
    Pattern.substNum,Term.subst] <;> rfl

def reflects (j : Kind) (P : Program 1) (x : Term n) :
    Test.Reflects (Safe.args3 x .zero .zero) (key j P) (predicate j P x) := by
  have h := Test.correct (Safe.args3 x .zero .zero) (plain j P (.var 0))
  rw [Receipt.sub] at h
  exact h

def certify {j : Kind} {P : Program 1} {e : Term n}
    (proof : Proof Δ (matchesNode j e x)) (bound : Proof Δ (Internal.lower (.unary P x) e))
    (h : Proof Δ (extra j x)) : Proof Δ (marked j P x) :=
  (reflects j P x).give (.conjIntro (introduce proof bound) h)

def tag : MatrixDispatch.Kind → Kind
  | .compute => .compute
  | .row => .row

def truth (a : Proof Δ (RawLeaf.aligned u)) (t : Proof Δ (truthAt u))
    (e : Proof Δ (.eq (registerNode u) x)) :
    Proof Δ (Truth.checked (BindSite.node u) (TreeScan.ctx x) (BindSite.data u) (BindSite.trees u)) :=
  Inputs.Archive.Links.Cert.Vault.Rows.rewrite
    (a.symmEq.eqTrans (mapOne .rightCode (mapOne .rightCode (mapOne .leftCode (mapOne .pred e)))))
    (.refl _) (.refl _) t

def checked (o : MatrixDispatch.Kind) (P : Program 1) (x u : Term n) :
    Proof [] (.imp (RawLeaf.aligned u) (.imp (truthAt u) (.imp (marked (tag o) P x)
      ((arithmetic o).support x u)))) := by
  let Ψ := [Formula.eq (registerNode u) x,marked (tag o) P x,truthAt u,RawLeaf.aligned u]
  have a : Proof Ψ (RawLeaf.aligned u) := .logical (.premise (.succ (.succ (.succ .zero))))
  have t : Proof Ψ (truthAt u) := .logical (.premise (.succ (.succ .zero)))
  have h : Proof Ψ (marked (tag o) P x) := .logical (.premise (.succ .zero))
  have b := (reflects _ _ _).take h
  have v := equality b.conjLeft (truth a t assumeEq)
  refine .impIntro (.impIntro (.impIntro (.impIntro ?_)))
  cases o with
  | compute => exact Number.prove v
  | row =>
    exact .conjIntro b.conjRight ((Number.level _ _ _).eqTrans
      (v.eqTrans (Number.level _ _ _).symmEq))

def clash (P : Program 1) (x u : Term n) :
    Proof [] (.imp (RawLeaf.aligned u) (.imp (truthAt u) (.imp (marked .nonzero P x)
      (Formula.eq (registerNode u) x).neg))) := by
  let Ψ := [Formula.eq (registerNode u) x,marked .nonzero P x,truthAt u,RawLeaf.aligned u]
  have a : Proof Ψ (RawLeaf.aligned u) := .logical (.premise (.succ (.succ (.succ .zero))))
  have t : Proof Ψ (truthAt u) := .logical (.premise (.succ (.succ .zero)))
  have h : Proof Ψ (marked .nonzero P x) := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (.impIntro (.impIntro
    (impossible ((reflects _ _ _).take h).conjLeft (truth a t assumeEq)))))

def evaluate (j : Kind) (P : Program 1) (env : Proof Γ (envOk W G₁)) (U X : Term 2)
    (h : Proof Γ (marked j P X)) :
    Row Γ W G₁ (Pattern.form (direct (Structural.vector U X)) (marked j P (.var 1))) := by
  let τ := Structural.vector U X
  let r := Quote.compile (key j P) env (Safe.args3 X .zero .zero)
  have s := (mapOne Target.numerals h).eqTrans (Structural.numeral τ true)
  refine r.row.cast (pairMove 1 ?_ s)
  exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode Quote.quoteZero (mapTwo .nodeCode Quote.quoteZero (.refl _))))))

end Receipt
end RawLeaf
end Stock
end Joint
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
