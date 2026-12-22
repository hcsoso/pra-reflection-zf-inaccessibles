import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentShapeCode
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

open TreeScan.Rename (act startAction)
open TreeScan.Rename.Target (atPair atRoof atBank atRow atNumEq atLt atNeg atJoin atExists entry)
open Elevate (joinMap tagMap)

def action (op : Program 2) (A : F) (η : Nat → Num → Term n) (d : Nat) (v v' : Nat → Term n)
    {r k : Term n} (room : Rename.Room Δ (code v η d A) r k)
    (h : ∀ i, Proof Δ (.eq (act op k r (v i)) (v' i))) :
    Proof Δ (.eq (entry op (code v η d A) r k) (code v' η d A)) := by
  match A with
  | .eq i j => exact (atPair op 0 (by decide) _ _ _ _).eqTrans (joinMap 0 (h i) (h j))
  | .mem i j => exact (atPair op 1 (by decide) _ _ _ _).eqTrans (joinMap 1 (h i) (h j))
  | .prec i j => exact (atPair op 2 (by decide) _ _ _ _).eqTrans (joinMap 2 (h i) (h j))
  | .roof i => exact (atRoof op _ _ _).eqTrans (tagMap 3 (h i))
  | .bank i => exact (atBank op _ _ _).eqTrans (tagMap 4 (h i))
  | .row t i => exact (atRow op _ _ _ _).eqTrans (joinMap 5 (.refl _) (h i))
  | .numEq a b => exact atNumEq op _ _ _
  | .lt a b => exact atLt op _ _ _
  | .neg a =>
    have q := bodySmaller (Δ := Δ) (.numeral 8) (code v η d a)
    exact (atNeg op _ _ _ room.fits).eqTrans (tagMap 8 (action op a η d v v' (room.below q) h))
  | .conj a b =>
    have l := leftSmaller (Δ := Δ) (.numeral 9) (code v η d a) (code v η d b)
    have u := rightSmaller (Δ := Δ) (.numeral 9) (code v η d a) (code v η d b)
    exact (atJoin op _ _ _ _ room.fits).eqTrans (joinMap 9 (action op a η d v v' (room.below l) h)
      (action op b η d v v' (room.below u) h))
  | .ex a =>
    have q := bodySmaller (Δ := Δ) (.numeral 10) (code (extend v) η d a)
    refine (atExists op _ _ _ room.fits).eqTrans (tagMap 10
      (action op a η d (extend v) (extend v') (room.bind q) ?_))
    intro i
    have e : Rename.Matches Δ op r k i v v' := fun j _ => h j
    exact e.more (room.deeper q) i (Nat.lt_succ_self _)
  | .exN a =>
    have q := bodySmaller (Δ := Δ) (.numeral 11) (code v η (d+1) a)
    exact (Elevate.small op _ _ _ room.fits).eqTrans (tagMap 11 (action op a η (d+1) v v' (room.below q) h))
termination_by structural A

def run (op : Program 2) (A : F) (η : Nat → Num → Term n) (d : Nat) (t : Term n) (v v' : Nat → Term n)
    (h : ∀ i, Proof Δ (.eq (.binary op (v i) t) (v' i))) :
    Proof Δ (.eq (.binary (Commute.targetRename op) (code v η d A) t) (code v' η d A)) :=
  (Commute.launch op _ _).eqTrans (action op A η d v v' (Rename.initial _ _) (fun i =>
    (startAction op _ _ _).eqTrans (h i)))

def specialize (A : F) (η : Nat → Num → Term n) (d : Nat) (t : Term n) (v v' : Nat → Term n)
    (h : ∀ i, Proof Δ (.eq (.binary instantiateIndex (v i) t) (v' i))) :
    Proof Δ (.eq (TreeScan.Inst.result (code v η d A) t) (code v' η d A)) :=
  run instantiateIndex A η d t v v' h
end Shape
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer