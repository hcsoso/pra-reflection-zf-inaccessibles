import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBinderIndex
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

open Aux.Rows (inductiveSet)
def restLeast (w : Term n) :=
  Shape.code (Shape.atW w) (Shape.realize Shape.trivialEnv) 0
    (F.all ((inductiveSet 0).imp (F.all ((belongsAt 0 3).imp (belongsAt 0 1)))))
def decompose (h : Proof Δ (mark g (.unary AuxCode.least w))) :
    Proof Δ (mark g (targetJoin (ind w) (restLeast w))) :=
  memTransport (.refl _) (Opening.Rmap
    (Shape.least 1 (Shape.atW w) (Shape.realize Shape.trivialEnv) 0)).symmEq h

def failInside (w g : Term n) :=
  let a := targetJoin (ind w) (Part.rep .zero)
  let b := deny (covered w)
  let y := cons (deny a) g
  Descend.fork a b g (Descend.fork (ind w) (Part.rep .zero) y (reject (ind w) y)
    (reject (Part.rep .zero) y)) (reject b g)

def failInsideAt (z : Term n) (h : Proof Δ (mark g (deny (insideAt w))))
    (u : Proof Δ (mark g (ind w))) (v : Proof Δ (mark g (Part.rep .zero)))
    (e : Proof Δ (mark g (deny (covered w)))) : Proof Δ (proofAt P z g (failInside w g)) :=
  fork S (negJoin h) (fork S (negJoin (here _ _)) (rejectAt S z (later _ u))
    (rejectAt S z (later _ v))) (rejectAt S z e)

def noMember (w g : Term n) :=
  let y := cons (deny (insideAt w)) g
  cutTree (insideAt w) g (Shape.insideTree w g)
    (AddressCode.unpack (ind w) (restLeast w) y
      (failInside w (cons (ind w) (cons (restLeast w) y))))

include S T B in
def noMemberAt (z : Term n) (cg : Proof Δ (canonical g)) (least : Proof Δ (mark g (.unary AuxCode.least w)))
    (v : Proof Δ (mark g (Part.rep .zero))) (e : Proof Δ (mark g (deny (covered w)))) :
    Proof Δ (proofAt P z g (noMember w g)) :=
  cut S (Shape.insideProof S T B w z cg) (unpack S (posJoin (later _ (decompose least)))
    (failInsideAt S z (later _ (later _ (here _ _))) (here _ _)
      (later _ (later _ (later _ v))) (later _ (later _ (later _ e)))))

def takeIndex (w g l : Term n) :=
  cutTree Shape.index g (AddressCode.witnessN (Part.rep .zero) (cons Shape.index g) l)
    (noIndex w (cons (deny Shape.index) g))
def choose (g l : Term n) :=
  cutTree existsAt g (AddressCode.witness (Part.rep .zero) (cons existsAt g) l) (Shape.existenceTree g)

include S T B N in
def takeIndexAt (cg : Proof Δ (canonical g)) (least : Proof Δ (mark g (.unary AuxCode.least w)))
    (u : Proof Δ (mark g (covered w)))
    (v : Proof Δ (proofAt P z (cons (Part.rep .zero) (liftN (cons Shape.index g))) l)) :
    Proof Δ (proofAt P z g (takeIndex w g l)) := by
  have r := NumberLift.rep (Δ := Δ) .zero
  have i := NumberLift.bind r
  exact cut S (witnessN N (pairCtx i cg) r (presentHead _ _) v)
    (noIndexAt S T B z (pairCtx (NumberLift.neg i) cg) (later _ least) (later _ u) (here _ _))

include S T B in
def chooseAt (cg : Proof Δ (canonical g))
    (v : Proof Δ (proofAt P z (cons (Part.rep .zero) (liftO (cons existsAt g))) l)) :
    Proof Δ (proofAt P z g (choose g l)) := by
  have r := NumberLift.rep (Δ := Δ) .zero
  exact cut S (witness S (pairCtx (NumberLift.obj r) cg) r (presentHead _ _) v)
    (Shape.existenceProof S T B z cg)
end Bind
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer