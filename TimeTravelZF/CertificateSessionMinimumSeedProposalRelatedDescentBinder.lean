import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBinderSub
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

theorem noIndexSub (σ : Fin n → Term m) (w g : Term n) :
    (noIndex w g).subst σ = noIndex (w.subst σ) (g.subst σ) := by
  simp only [noIndex,negative,omegaTreeSub,reject,useIff,implies,equivalent,impAt,Shape.index,omegaAt,Terms.forkSub,Terms.cutSub,Terms.clashTreeSub,Terms.doubleTreeSub,unpackSub,covered,member,TreeScan.rendered,deny,cons,targetJoin,joinCode,tagTerm,Part.rep,Term.subst_binary,Term.subst_unary,numberSubst,Term.subst_zero]

theorem noMemberSub (σ : Fin n → Term m) (w g : Term n) :
    (noMember w g).subst σ = noMember (w.subst σ) (g.subst σ) := by
  simp only [noMember,insideTreeSub,failInside,reject,restLeastSub,indSub,insideAt,Terms.forkSub,Terms.cutSub,Terms.clashTreeSub,unpackSub,covered,member,TreeScan.rendered,deny,cons,targetJoin,joinCode,tagTerm,Part.rep,Term.subst_binary,Term.subst_unary,numberSubst,Term.subst_zero]

theorem readBodySub (σ : Fin n → Term m) (w b c g l : Term n) :
    (readBody w b c g l).subst σ = readBody (w.subst σ) (b.subst σ) (c.subst σ) (g.subst σ) (l.subst σ) := by
  simp only [readBody,pending,labeled,takeIndex,noIndexSub,Shape.index,numInstance,NumberFormula.D,NumberLift.lifted,Consistency.num,Term.subst_one,variableZero,witnessNSub,witnessSub,unpackSub,Terms.keepSub,openAtSub,Terms.cutSub,Inert.rawSub,liftO,liftN,covered,member,TreeScan.rendered,deny,cons,targetJoin,joinCode,tagTerm,Part.rep,Term.subst_binary,Term.subst_unary,numberSubst,Term.subst_zero]

theorem giveBodySub (σ : Fin n → Term m) (w b c g l : Term n) :
    (giveBody w b c g l).subst σ = giveBody (w.subst σ) (b.subst σ) (c.subst σ) (g.subst σ) (l.subst σ) := by
  simp only [giveBody,chooseCtx,Bind.choose,objInstance,Terms.forkSub,noMemberSub,existsAt,existenceTreeSub,Elevate.run,witnessNSub,witnessSub,Term.subst_ternary,Term.subst_one,Terms.keepSub,openAtSub,Terms.cutSub,Inert.rawSub,liftO,liftN,covered,member,TreeScan.rendered,deny,cons,targetJoin,joinCode,tagTerm,Part.rep,Term.subst_binary,Term.subst_unary,numberSubst,Term.subst_zero]

theorem runSub (σ : Fin n → Term m) (s l : Term n) :
    (run s l).subst σ = run (s.subst σ) (l.subst σ) := by
  simp only [run,Traversal.choose,readBodySub,giveBodySub,wAt,mat,sig,flag,arg,Descend.widthAt,localCtx,TupleCode.first,TupleCode.rest,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def program : Term 3 := run (.var 0) (.var 1)
include S T B N in
def certified : Binder P Bind.program := by
  intro n Δ s l z h t u
  unfold Bind.program
  rw [runSub]
  exact step S T B N h t u
end Bind
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer