import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentShapeEmbed
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookRecipe
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsLift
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

open Inaccessible.Induction Aux Aux.Replay
open TreeScan.Library.Encode (val ident)
open Source.Quote (form num lit)
open TreeScan.Rename (extend)
namespace Shape

open Transfer.Index (Idx entry)
open Aux.Rows (leastInductive inductiveSet represents hasIndex)
open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation (concrete Numerals.raiseVar)
open Elevate (tagMap joinMap)
open Opening.Specialize (Support)

def repAt (t : Num) (i : Nat) (v : Nat → Term n) (η : Nat → Num → Term n) (d : Nat) :
    Proof Δ (.eq (Terms.rep (η d t) (v i)) (code v η d (represents t i))) := by
  have e := rendered (Δ := Δ) (.eq (i+1) 0) (extend v) η d
  exact tagMap 10 (joinMap 9 (.refl _) ((Terms.sameRaw _ _).symmEq.eqTrans e))

def literalRep : Proof Δ (.eq (Part.rep .zero) (.numeral (formulaCode (represents (.var 0) 0)))) :=
  (Consistency.rawRep _ _).eqTrans
    ((Terms.repMap (slotId 0 0).symmEq (.refl .zero)).eqTrans
      ((repAt (.var 0) 0 Term.numeral (realize trivialEnv) 0).eqTrans (rootCode _)))

def omegaA : F := .conj (leastInductive 1) (.neg ((belongsAt 0 1).iff (hasIndex 0)))
def insideA : F := .conj (.conj (inductiveSet 1) (represents (.var 0) 0)) (.neg (belongsAt 0 1))
def existenceA : F := .neg (.ex (represents (.var 0) 0))

def atW (w : Term n) := ZF.push .zero (ZF.push w Term.numeral)
def covered (w : Term n) := member .zero w
def index : Term n := tagTerm 11 (Part.rep .zero)
def impAt (x y : Term n) := deny (targetJoin x (deny y))
def equivalent (w : Term n) := targetJoin (impAt (covered w) index) (impAt index (covered w))
def omegaAt (w : Term n) := targetJoin (.unary AuxCode.least w) (deny (equivalent w))
def ind (w : Term n) := code (atW w) (realize trivialEnv) 0 (inductiveSet 1)
def insideAt (w : Term n) := targetJoin (targetJoin (ind w) (Part.rep .zero)) (deny (covered w))
def existsAt : Term n := tagTerm 10 (Part.rep .zero)
def variableZero : Term n := tagTerm 0 .zero
def indices : Nat → Term n := ZF.push variableZero trivialEnv

def omegaCode (w : Term n) :
    Proof Δ (.eq (omegaAt w) (code (atW w) (realize trivialEnv) 0 omegaA)) := by
  have a := least (Δ := Δ) 1 (atW w) (realize trivialEnv) 0
  have b := belongs (Δ := Δ) 0 1 (atW w) (realize trivialEnv) 0
  have r := (Consistency.rawRep (Δ := Δ) .zero .zero).eqTrans
    (repAt (.var 0) 0 (atW w) (realize trivialEnv) 1)
  have c := tagMap 11 r
  exact joinMap 9 a (tagMap 8 (joinMap 9 (tagMap 8 (joinMap 9 b (tagMap 8 c)))
    (tagMap 8 (joinMap 9 c (tagMap 8 b)))))

def freshRep (v : Nat → Term n) (h : v 0 = .zero) :
    Proof Δ (.eq (Part.rep .zero) (code v (realize indices) 0 (represents (.var 0) 0))) := by
  have a := repAt (Δ := Δ) (.var 0) 0 v (realize indices) 0
  rw [h] at a
  exact (Consistency.rawRep .zero .zero).eqTrans
    ((Terms.repMap (slotId 0 0).symmEq (.refl .zero)).eqTrans a)

def insideCode (w : Term n) :
    Proof Δ (.eq (insideAt w) (code (atW w) (realize indices) 0 insideA)) := by
  have e : ind w = code (atW w) (realize indices) 0 (inductiveSet 1) := by
    change code _ _ _ (F.embed (ZF.Bisimulation.templates.translate (ZF.Omega.inductiveSet 1))) =
      code _ _ _ (F.embed (ZF.Bisimulation.templates.translate (ZF.Omega.inductiveSet 1)))
    rw [embedEq,embedEq]
  unfold insideAt
  rw [e]
  exact joinMap 9 (joinMap 9 (.refl _) (freshRep _ rfl))
    (tagMap 8 (belongs 0 1 (atW w) (realize indices) 0))

def existenceCode : Proof Δ (.eq (deny existsAt) (code Term.numeral (realize indices) 0 existenceA)) :=
  tagMap 8 (tagMap 10 (freshRep (extend Term.numeral) rfl))

def omegaTree (w g : Term n) := recipe ⟨5,by decide⟩ omegaA g [.object w, .object .zero]
def insideTree (w g : Term n) := recipe ⟨6,by decide⟩ insideA g [.number variableZero, .object w, .object .zero]
def existenceTree (g : Term n) := recipe ⟨4,by decide⟩ existenceA g [.number variableZero]

variable (S : Opening.Supports .number P NumberLift.check) (T : Support P concrete) (B : Books P)
include S T B in
def omegaProof (w z : Term n) (cg : Proof Δ (canonical g)) :
    Proof Δ (proofAt P z (cons (omegaAt w) g) (omegaTree w g)) :=
  proofMap (mapTwo .nodeCode (omegaCode w) (.refl _)) (.refl _)
    (derive S T B ⟨5,by decide⟩ omegaA [.object w, .object .zero] rfl z cg ())
include S T B in
def insideProof (w z : Term n) (cg : Proof Δ (canonical g)) :
    Proof Δ (proofAt P z (cons (insideAt w) g) (insideTree w g)) :=
  proofMap (mapTwo .nodeCode (insideCode w) (.refl _)) (.refl _)
    (derive S T B ⟨6,by decide⟩ insideA [.number variableZero, .object w, .object .zero] rfl z cg
      ⟨NumberLift.variableAt _,()⟩)
include S T B in
def existenceProof (z : Term n) (cg : Proof Δ (canonical g)) :
    Proof Δ (proofAt P z (cons (deny existsAt) g) (existenceTree g)) :=
  proofMap (mapTwo .nodeCode existenceCode (.refl _)) (.refl _)
    (derive S T B ⟨4,by decide⟩ existenceA [.number variableZero] rfl z cg
      ⟨NumberLift.variableAt _,()⟩)
end Shape
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer