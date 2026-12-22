import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineOpenRecipe
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookChoose
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentAssemble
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
open Sequence (headEq restEq)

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

open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Transfer Aux Aux.Replay
open Verify.Grammar (fixedLit)
open AddressCode (pack quoted)
open TreeSyntax (binary quote labelOk packOk cellOk)


namespace Width
open ObjectWalk.DiagonalRead (accepts widthTest)


def ofProof (h : Proof Δ (proofAt P z g l)) :
    Proof Δ (.eq (TreeScan.ctx (Evaluation.lower l)) (C g)) := h.conjRight.conjRight.conjLeft

def rep (t : Term n) (lt : Proof Δ (Internal.lower d (.unary .succ i))) :
    Proof Δ (ObjectRoom.valid d (Terms.rep t i)) :=
  ObjectRoom.move (Shape.repAt (.var 0) 0 (fun _ => i) (fun _ _ => t) 0)
    (scope (Aux.Rows.represents (.var 0) 0) _ _ (m := 1) (by decide) (fun _ _ => lt))

def single (a g : Term n) (child : Proof Δ (wide (.unary .succ d) l)) :
    Proof Δ (wide d (Shell.singleTree a g l)) :=
  witness a (cons (Shell.ex a) g) (keep _ _ child)

def choose (t b g : Term n) (ht : Proof Δ (NumberLift.term t)) (fb : Proof Δ (fits (.unary .succ d) b))
    (ctx : Proof Δ (.eq (TreeScan.ctx (Evaluation.lower l))
      (C (cons (deny b) (cons (Terms.rep t .zero) (AddressCode.liftO g))))))
    (child : Proof Δ (wide (.unary .succ d) l)) :
    Proof Δ (wide d (Shell.chooseTree t b g l)) := by
  have lt := TreeScan.incBound (fitOfGap (Δ := Δ) (zeroAdd d))
  have f := formula (NumberLift.obj (Terms.repFixed ht .zero)) (ObjectRoom.bind (rep t lt))
  exact cut f (single (Terms.rep t .zero) g
    (object (Elevate.run b .one) .zero b _ _ lt fb ctx child))
    (recipe ⟨4,by decide⟩ Shape.existenceA g [.number t] rfl ⟨ht,()⟩ ()) g

end Width
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
