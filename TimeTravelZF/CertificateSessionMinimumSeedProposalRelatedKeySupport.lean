import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedKeyTest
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

def supports (rule : ∀ {n : Nat} {Δ : List (Formula n)} {k : Structural.Kind} {x : Term n} (z : Term n),
      Proof Δ (Structural.condition k x) → Proof Δ (.eq (.binary P z x) .one))
    (includeRaw : ∀ {n : Nat} {Δ : List (Formula n)} {x z : Term n},
      Proof Δ (ChoiceCode.holds test z x) → Proof Δ (ChoiceCode.holds P z x)) :
    Opening.Supports .number P NumberLift.check where
  rule := rule
  lift := by intro n Δ z x d i e; cases e
  number := by
    intro n Δ z x d i l _ guard _ _ _ m ctx nz
    let g := Opening.contextAt .number x d i
    let a := Opening.argumentAt .number x i
    have fixed : Proof Δ (NumberLift.canonical g) :=
      ((NumberLift.spineAll x (.binary .sub d (.unary .succ i))).impElim (NumberLift.checked guard)).conjRight
    have can := NumberLift.renameCtx fixed fixed
    have step := NumberLift.guarded i guard
    exact includeRaw (give z (atCell (.conjIntro can (.conjIntro (.refl _)
      (.conjIntro (Archive.Links.memberBridge m) (.conjIntro
        (ctx.eqTrans (mapTwo .nodeCode (.refl a) step)) nz))))))

end RawNumber
end ChoiceCode
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
