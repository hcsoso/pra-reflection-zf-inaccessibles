import TimeTravelZF.CertificateSessionMinimumSeedProposalDirectStock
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

namespace DirectGate
open RawLeaf (aligned extract registers read)
open NumberGate (off evaluateGate)
open ClaimCode.Path (fromEnv)
open SourceProgram.Checked.AllowanceRead (target)
open Uniform.Fields.SeedScanner
open Template (Row pairMove)
open Structural (vector)
variable {W G₁ U X : Term 2} {Γ : List (Formula 2)} {q : Program 3}
attribute [local irreducible] TreeScan.scan


def code (p : Program 2) : Program 3 :=
  Travel.Inputs.Test.code (Formula.eq (.binary p (.var (n := 3) 0) (TreeScan.ctx (.var 0))) .one)
def accepts (p : Program 2) (x : Term n) := Formula.eq (.ternary (code p) x .zero .zero) .one

def reflects (p : Program 2) (x : Term n) :
    Travel.Inputs.Test.Reflects (Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.triple x .zero .zero) (code p)
      (.eq (.binary p x (TreeScan.ctx x)) .one) := by
  have h := Travel.Inputs.Test.correct (Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.triple x .zero .zero)
    (QuantifierFree.eq (.binary p (.var (n := 3) 0) (TreeScan.ctx (.var 0))) .one)
  simp only [Formula.subst,Term.subst_binary,Term.subst_one,TreeScan.ctx,TreeScan.fields,
    Script.Scan.tl,Script.Scan.hd,Term.subst_unary,Term.subst] at h
  exact h

def move (p : Program 2) (x u : Term n) :
    Proof [] (.imp (aligned u) (.imp (off p u)
      (.imp (accepts p x) (Formula.eq (registerNode u) x).neg))) := by
  let Ψ := [Formula.eq (registerNode u) x,accepts p x,off p u,aligned u]
  have e : Proof Ψ (.eq (registerNode u) x) := .logical (.premise .zero)
  have a : Proof Ψ (accepts p x) := .logical (.premise (.succ .zero))
  have no : Proof Ψ (off p u) := .logical (.premise (.succ (.succ .zero)))
  have eq : Proof Ψ (aligned u) := .logical (.premise (.succ (.succ (.succ .zero))))
  have c : Proof Ψ (.eq (Read.context u) (TreeScan.ctx x)) :=
    eq.symmEq.eqTrans (mapOne .rightCode (mapOne .rightCode (mapOne .leftCode (mapOne .pred e))))
  have h := (mapTwo p e c).eqTrans ((reflects p x).take a)
  exact .impIntro (.impIntro (.impIntro (.impIntro
    (no.impElim ((evaluateGate (Δ := Ψ) p u).raw.eqTrans h)))))

def evaluate (o : Program 2) (env : Proof Γ (envOk W G₁)) (U X : Term 2)
    (h : Proof Γ (accepts o X)) :
    Row Γ W G₁ (Pattern.form (direct (Structural.vector U X)) (accepts o (.var 1))) := by
  let τ := Structural.vector U X
  let r := Quote.compile (code o) env (Safe.args3 X .zero .zero)
  have s := (mapOne Target.numerals h).eqTrans (Structural.numeral τ true)
  refine r.row.cast (pairMove 1 ?_ s)
  exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode Quote.quoteZero (mapTwo .nodeCode Quote.quoteZero (.refl _))))))

def derive (o : Program 2) (gt : 3 < T.arity) (good : T.Good Γ)
    (env : Proof Γ (envOk W G₁)) (v : Proof Γ (expression W U))
    (src : HistoryRow L Γ W G₁ (T.form (direct (Structural.vector U X)) (Bridge.source q (.var 0))))
    (ban : HistoryRow L Γ W G₁ (Pattern.form (direct (Structural.vector U X)) (off o (.var 0))))
    (h : Proof Γ (accepts o X)) :
    HistoryRow L Γ W G₁ (Assembly.neg (equals (T.expr (Structural.vector U X) (registerNode (.var 0))) (target X))) := by
  let τ := Structural.vector U X
  let val := directValid (Structural.valid X v)
  let e := ((extract T q (.var (n := 4) 0)).run good val (fromEnv env)).history L
  let a := (e.apply src).cast (T.staticForm (direct τ) (aligned (.var 0))
    (Nat.lt_of_lt_of_le (by decide : Slot.formulaPeak (aligned (.var (n := 4) 0)) < 4) gt)).symmEq
  let law := (Template.Standard.applyFixed val (fromEnv env) (move o (.var 1) (.var 0))).history L
  let hit := ((law.apply a).apply ban).apply ((evaluate o env U X h).history L)
  exact hit.cast (pairMove 3 (pairMove 1 (T.staticTerm τ (registerNode (.var 0))
    (Nat.lt_of_lt_of_le (by decide : Slot.termPeak (registerNode (.var (n := 4) 0)) < 4) gt))
    (.refl _)) (.refl _))

variable (E : Engines) (k : Nat) (u : Term 2) (fit : Space d)
local notation "T₀" => ForEngine.frame E k d (TreeSyntax.guard u)
variable {Γ : List (Formula 2)} {W G₁ y : Term 2}


theorem scope (o : Program 2) (σ : Slots 2 31) (p y : Term 2) :
    Pattern.form (registers σ p) (off o (.var 0)) =
    Pattern.form (direct (Structural.vector (Structural.reg σ p) y)) (off o (.var 0)) := rfl

def miss (o : Program 2) (p : Term 2) (v : Admissible hypotheses σ W)
    (src : Proof Γ (ContextCode.source.subst (Input.small p)))
    (env : Proof Γ (envOk (W.subst (Input.small p)) G₁))
    (bound : Slot.formulaPeak (off o (.var (n := 31) 0)) < d)
    (launch : HistoryRow L Γ (W.subst (Input.small p)) G₁
      (entry T₀ σ p (Bridge.source (scannerAt fit) (.var 0))))
    (ban : HistoryRow L Γ (W.subst (Input.small p)) G₁
      (entry T₀ σ p (off o (.var 0))))
    (h : Proof Γ (accepts o y)) :
    HistoryRow L Γ (W.subst (Input.small p)) G₁
      (Assembly.neg (equals (((T₀).expr (σ 0) (registerNode (.var 0))).subst (Input.small p))
        (target y))) := by
  have ok := Structural.projected (Γ := Γ) E k u p (d := d)
  have r := Input.project (v.valid 0 0) p src
  simp only [expression,Formula.subst,Term.subst_binary,Term.subst_one] at r
  have no := ban.cast (RawLeaf.read (A := off o (.var 0)) (T := T₀) p (.imp (.eq _ _) .falsum) bound src)
  rw [scope _ _ _ y] at no
  rw [Structural.scopeSource _ _ _ _ y] at launch
  rw [Structural.scopeNode _ _ _ y]
  exact derive o fit.wide ok env r launch no h

end DirectGate
end Stock
end Joint
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
