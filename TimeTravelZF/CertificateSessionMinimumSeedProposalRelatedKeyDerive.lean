import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedKeySupport
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedKeyRule
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping
open Uniform.Fields.SeedScanner.Quote (Link)
open SourceProgram.Checked.AllowanceRead (target)
open Safe (apply3)


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open FixedLookup.NumberGate.LiteralPass (remainingThree)
open Slot (registerNode)
open HistoryInduction
namespace ChoiceCode
attribute [local irreducible] Arithmetic.Certificate.program
variable {R S : Program 2} {s l j : Term n}


open Joint.Stock (Visit Rows input premises entry)
open TreeSyntax (treeAt)
open Structural (Kind)
variable (E : Engines) (k : Nat) (u : Term 2) (fit : Space d) (Ξ : List (Formula 31))
variable {σ : Slots 2 31} {W G Y Z : Term 2}
local notation "T₀" => ForEngine.frame E k d (TreeSyntax.guard u)

variable {E k u fit Ξ}
variable {P Q : Program 2}

open FixedLookup.NumberGate (truthAt)
open Joint.Stock (RawLeaf)
open Joint.Stock.RawLeaf
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric


open Dynamic.Session.PhysicalLaunch
open Dynamic.Session
open Slot (registerContext)
open Script.Scan (nonzeroTerm)
open FixedLookup.NumberGate (off)
namespace RawNumber
variable {a b c g l x y z : Term n} {q : Program 3} {S : Slot 2}

def ceiling (a b : Nat) := max (a+1) (b+1)
def width := ceiling (Slot.formulaPeak form) (Slot.formulaPeak (marked (.var (n := 4) 1)))

open Structural (reg)
variable {U X₀ : Term 2}
def evaluate (flag : Program 3) (env : Proof Γ (envOk W G)) (U X₀ : Term 2)
    (h : Proof Γ (ChoiceCode.accept flag X₀)) :
    Row Γ W G (Pattern.form (direct (Structural.vector U X₀)) (ChoiceCode.accept flag (.var 1))) := by
  let τ := Structural.vector U X₀
  let r := Quote.compile flag env (Safe.args3 X₀ .zero .zero)
  have s := (mapOne Target.numerals h).eqTrans (Structural.numeral τ true)
  refine r.row.cast (Template.pairMove 1 ?_ s)
  exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode Quote.quoteZero (mapTwo .nodeCode Quote.quoteZero (.refl _))))))

theorem scopeBan (S : Slot 2) (σ : Slots 2 31) (p : Term 2) (p₀ : Program 2) (x : Term 2) :
    entry S σ p (off p₀ (.var 0)) =
      (Rename.slot (Input.small p) S).form (direct (Structural.vector (reg σ p) x))
        (off p₀ (.var 0)) := by
  rw [Joint.Stock.entry,Rename.subForm]
  rfl


def derive (flag : Program 3) (p₀ : Program 2)
    (cap : Slot.formulaPeak (ChoiceCode.accept flag (.var (n := 4) 1)) < S.arity)
    (pf : Procedure S [] (.imp (Bridge.source q (.var (n := 4) 0)) (.imp (off p₀ (.var 0))
      (.imp (ChoiceCode.accept flag (.var 1)) (.imp (.eq (TreeScan.lhs (.var 1)) (.var 2))
        (.imp (TreeScan.accepted q (.var 2)) (Formula.eq (registerNode (.var 0)) (.var 1)).neg)))))) (gt : 3 < S.arity) (good : S.Good Γ)
    (env : Proof Γ (envOk W G)) (v : Proof Γ (expression W U))
    (src : HistoryRow L Γ W G (S.form (direct (Structural.vector U X₀)) (Bridge.source q (.var 0))))
    (ban : HistoryRow L Γ W G (S.form (direct (Structural.vector U X₀)) (off p₀ (.var 0))))
    (h : Proof Γ (ChoiceCode.accept flag X₀))
    (left : HistoryRow L Γ W G (S.form (direct (Structural.vector U X₀)) (TreeScan.accepted q (.var 2)))) :
    HistoryRow L Γ W G (Assembly.neg (equals (S.expr (Structural.vector U X₀) (registerNode (.var 0))) (target X₀))) := by
  let θ := Structural.vector U X₀
  let pre := (evaluate flag env U X₀ h).cast (S.staticForm (direct θ) (ChoiceCode.accept flag (.var 1)) cap)
  let row := (pf.run good (directValid (Structural.valid X₀ v)) (fromEnv env)).history L
  let j := ((row.apply src).apply ban).apply (pre.history L)
  let z := j.apply ((Structural.leftAt (S := S) gt env U X₀).history L)
  exact z.apply left


end RawNumber
end ChoiceCode
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
