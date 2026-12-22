import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentConnect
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

def code (v : Nat → Term n) (η : Nat → Num → Term n) (d : Nat) : F → Term n
  | .eq i j => joinCode 0 (v i) (v j)
  | .mem i j => joinCode 1 (v i) (v j)
  | .prec i j => joinCode 2 (v i) (v j)
  | .roof i => tagTerm 3 (v i)
  | .bank i => tagTerm 4 (v i)
  | .row t i => joinCode 5 (η d t) (v i)
  | .numEq a b => joinCode 6 (η d a) (η d b)
  | .lt a b => joinCode 7 (η d a) (η d b)
  | .neg a => tagTerm 8 (code v η d a)
  | .conj a b => targetJoin (code v η d a) (code v η d b)
  | .ex a => tagTerm 10 (code (extend v) η d a)
  | .exN a => tagTerm 11 (code v η (d+1) a)

def literal (_ : Nat) (t : Num) : Term n := val (Source.Quote.num t)

theorem extendNumeral : extend (Term.numeral : Nat → Term n) = Term.numeral := by
  funext i
  cases i <;> rfl

def digit (i : Nat) : Proof Δ (.eq (val (lit i)) (.numeral i)) :=
  numeralEquation Library.Encode.args i

def atLiteral (A : F) (d : Nat) :
    Proof Δ (.eq (val (Source.Quote.form A)) (code Term.numeral literal d A)) := by
  match A with
  | .eq i j => exact Library.Encode.tag 0 (Library.Encode.join (digit i) (digit j))
  | .mem i j => exact Library.Encode.tag 1 (Library.Encode.join (digit i) (digit j))
  | .prec i j => exact Library.Encode.tag 2 (Library.Encode.join (digit i) (digit j))
  | .roof i => exact Library.Encode.tag 3 (digit i)
  | .bank i => exact Library.Encode.tag 4 (digit i)
  | .row t i => exact Library.Encode.tag 5 (Library.Encode.join (ident _) (digit i))
  | .numEq a b => exact Library.Encode.tag 6 (Library.Encode.join (ident _) (ident _))
  | .lt a b => exact Library.Encode.tag 7 (Library.Encode.join (ident _) (ident _))
  | .neg a => exact Library.Encode.tag 8 (atLiteral a d)
  | .conj a b => exact Library.Encode.tag 9 (Library.Encode.join (atLiteral a d) (atLiteral b d))
  | .ex a =>
    rw [code,extendNumeral]
    exact Library.Encode.tag 10 (atLiteral a d)
  | .exN a => exact Library.Encode.tag 11 (atLiteral a (d+1))
termination_by structural A
end Shape
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer