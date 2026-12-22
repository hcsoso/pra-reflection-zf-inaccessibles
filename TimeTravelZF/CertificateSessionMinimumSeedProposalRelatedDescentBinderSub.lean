import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBinderStep
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsSubParts
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenNumber
import TimeTravelZF.CertificateSessionMinimumSeedProposalStockAccess
import TimeTravelZF.CertificateSessionMinimumSeedScannerEither
import TimeTravelZF.CertificateSessionMinimumSeedSwitchLoop
import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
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

namespace Bind
open Inaccessible.Induction Aux Aux.Replay
open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation (concrete)
open Shape (covered equivalent omegaAt insideAt impAt variableZero index existsAt ind)
open Elevate (tagMap joinMap)
open AddressCode (liftO liftN)
open NumberLift (fixed)
variable (S : Opening.Supports .number P NumberLift.check) (T : Opening.Specialize.Support P concrete)
    (B : Books P) (N : NumberRule P)

open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related
open Descent.Inert (rawCtx)
open Archive.Links (memberBridge)
open Swap (objCons numberCons)
variable {f c : Term n}

open Terms (forkSub cutSub keepSub clashTreeSub doubleTreeSub recipeSub argSubst)


theorem witnessSub (σ : Fin n → Term m) (a g l : Term n) :
    (AddressCode.witness a g l).subst σ = AddressCode.witness (a.subst σ) (g.subst σ) (l.subst σ) := by
  simp only [AddressCode.witness,AddressCode.one,AddressCode.nil,AddressCode.cell,AddressCode.label,AddressCode.quoted,AddressCode.pair,AddressCode.pack,AddressCode.app,Term.subst_unary,Term.subst_binary,Term.subst_zero,numberSubst]

theorem witnessNSub (σ : Fin n → Term m) (a g l : Term n) :
    (AddressCode.witnessN a g l).subst σ = AddressCode.witnessN (a.subst σ) (g.subst σ) (l.subst σ) := by
  simp only [AddressCode.witnessN,AddressCode.one,AddressCode.nil,AddressCode.cell,AddressCode.label,AddressCode.quoted,AddressCode.pair,AddressCode.pack,AddressCode.app,Term.subst_unary,Term.subst_binary,Term.subst_zero,numberSubst]

theorem unpackSub (σ : Fin n → Term m) (a b g l : Term n) :
    (AddressCode.unpack a b g l).subst σ = AddressCode.unpack (a.subst σ) (b.subst σ) (g.subst σ) (l.subst σ) := by
  simp only [AddressCode.unpack,AddressCode.one,AddressCode.nil,AddressCode.cell,AddressCode.label,AddressCode.quoted,AddressCode.pair,AddressCode.pack,AddressCode.app,Term.subst_unary,Term.subst_binary,Term.subst_zero,numberSubst]

theorem openAtSub (σ : Fin n → Term m) (j : Nat) (a w g l : Term n) :
    (Opening.Specialize.openAt j a w g l).subst σ = Opening.Specialize.openAt j (a.subst σ) (w.subst σ) (g.subst σ) (l.subst σ) := by
  simp only [Opening.Specialize.openAt,AddressCode.one,AddressCode.nil,AddressCode.cell,AddressCode.label,AddressCode.quoted,AddressCode.pair,AddressCode.pack,AddressCode.app,Term.subst_unary,Term.subst_binary,Term.subst_zero,numberSubst]

theorem indSub (σ : Fin n → Term m) (w : Term n) :
    (Shape.ind w).subst σ = Shape.ind (w.subst σ) := by
  simp only [Shape.ind,Shape.atW,Terms.codeSub,Terms.pushSub,Terms.numeralSub,Terms.trivialSub,Term.subst_zero]

theorem restLeastSub (σ : Fin n → Term m) (w : Term n) :
    (restLeast w).subst σ = restLeast (w.subst σ) := by
  simp only [restLeast,Shape.atW,Terms.codeSub,Terms.pushSub,Terms.numeralSub,Terms.trivialSub,Term.subst_zero]

theorem omegaTreeSub (σ : Fin n → Term m) (w g : Term n) :
    (Shape.omegaTree w g).subst σ = Shape.omegaTree (w.subst σ) (g.subst σ) := by
  simp only [Shape.omegaTree,recipeSub,List.map_cons,List.map_nil,argSubst,Term.subst_zero]

theorem insideTreeSub (σ : Fin n → Term m) (w g : Term n) :
    (Shape.insideTree w g).subst σ = Shape.insideTree (w.subst σ) (g.subst σ) := by
  simp only [Shape.insideTree,recipeSub,List.map_cons,List.map_nil,argSubst,variableZero,tagTerm,Term.subst_binary,numberSubst,Term.subst_zero]

theorem existenceTreeSub (σ : Fin n → Term m) (g : Term n) :
    (Shape.existenceTree g).subst σ = Shape.existenceTree (g.subst σ) := by
  simp only [Shape.existenceTree,recipeSub,List.map_cons,List.map_nil,argSubst,variableZero,tagTerm,Term.subst_binary,numberSubst,Term.subst_zero]

end Bind
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer