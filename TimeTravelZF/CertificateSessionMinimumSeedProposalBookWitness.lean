import TimeTravelZF.CertificateSessionMinimumSeedProposalBookAssemble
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


namespace Descent
open TupleCode (first rest)
open Script.Scan (nonzeroTerm liveEq)
open Traversal (Rules choose)
attribute [local irreducible] Arithmetic.Certificate.program
variable {x y z a b d k s l h j w : Term n}



open Descend (widthAt flag localCtx pos opp deny)
open TreeScan (present)
variable {P : Program 2} {atom binder : Term 3}

open Script.Scan (needLive passLive)
open ArityProgram (formulaArity)
open Descend (arg nextNeg nextConj nextEx)


open OpenCode (Part)
open TreeScan (memTransport presentHead presentTail)
open NumberLift (canonical pairCtx renameCtx)
variable {g : Term n}

open Lowering
open Opening (C R good)
open TreeScan (clashCell cutCell unaryCell terminal deniedCtx)
open TreeSyntax (ok)
open Evaluation (raw)
variable {S : Opening.Supports .number P NumberLift.check}

open Inaccessible.Induction Aux Aux.Replay
open TreeScan.Library.Encode (val ident)
open Source.Quote (form num lit)
open TreeScan.Rename (extend)

open ChoiceCode
def NumberRule (P : Program 2) :=
  ∀ {n : Nat} {Δ : List (Formula n)} {x z : Term n},
    Proof Δ (ChoiceCode.holds ChoiceCode.RawNumber.test z x) → Proof Δ (ChoiceCode.holds P z x)

def witness (S : Opening.Supports .number P NumberLift.check)
    (cg : Proof Δ (NumberLift.canonical g)) (ha : Proof Δ (NumberLift.fixed a))
    (mem : Proof Δ (present g (tagTerm 10 a)))
    (child : Proof Δ (proofAt P z (cons a (AddressCode.liftO g)) l)) :
    Proof Δ (proofAt P z g (AddressCode.witness a g l)) := by
  have ctx := child.conjRight.conjRight.conjLeft.eqTrans ((Opening.push _ _).eqTrans
    (mapTwo .nodeCode (.refl _) (Elevate.contexts _)))
  have m := memTransport cg (Elevate.tagMap 10 ha) mem
  have live := child.conjRight.conjLeft
  exact .conjIntro (TreeSyntax.cellOk _ (TreeSyntax.labelOk 6 (TreeSyntax.quote _)) child.conjLeft)
    (Opening.trans (.refl _) ((mapOne lowerCode (Opening.cell 6 (AddressCode.quoted a) g l)).eqTrans
      (TreeScan.lowerWitness _ _ _))
      (Opening.branch (by decide) (S.rule z (k := .witness) (Structural.Build.witness m ctx live))
        child.conjRight.conjRight.conjRight))

def witnessN (N : NumberRule P)
    (cg : Proof Δ (NumberLift.canonical g)) (ha : Proof Δ (NumberLift.fixed a))
    (mem : Proof Δ (present g (tagTerm 11 a)))
    (child : Proof Δ (proofAt P z (cons a (AddressCode.liftN g)) l)) :
    Proof Δ (proofAt P z g (AddressCode.witnessN a g l)) := by
  have ctx := child.conjRight.conjRight.conjLeft.eqTrans ((Opening.push _ _).eqTrans
    (mapTwo .nodeCode (.refl _) (NumberLift.commute cg)))
  have m := memTransport cg (Elevate.tagMap 11 ha) mem
  have live := child.conjRight.conjLeft
  have can := NumberLift.renameCtx cg cg
  exact .conjIntro (TreeSyntax.cellOk _ (TreeSyntax.labelOk 8 (TreeSyntax.quote _)) child.conjLeft)
    (Opening.trans (.refl _) ((mapOne lowerCode (Opening.cell 8 (AddressCode.quoted a) g l)).eqTrans
      (TreeScan.Library.Encode.lowerWitnessN _ _ _))
      (Opening.branch (by decide) (N (RawNumber.give z (RawNumber.atCell (.conjIntro can
        (.conjIntro (.refl _) (.conjIntro (Archive.Links.memberBridge m) (.conjIntro ctx live)))))))
        child.conjRight.conjRight.conjRight))
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
