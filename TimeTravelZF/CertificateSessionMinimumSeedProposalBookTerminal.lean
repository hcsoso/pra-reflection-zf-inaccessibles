import TimeTravelZF.CertificateSessionMinimumSeedProposalBookShell
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsAvailable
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


namespace Shell
open Shape.Compare.Local (has)
open Shape.Compare
variable {c : Term n}


open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation (concrete)
open Opening.Specialize (Support)
open NumberLift (fixed term)
open Terms (rep repFixed)
open Shape.Compare (number relation)
open Local (tail head pick)
variable (S : Opening.Supports .number P NumberLift.check) (T : Support P concrete) (B : Books P)

def ofRaw (cg : Proof Δ (canonical g)) (fa : Proof Δ (fixed a)) (h : Proof Δ (present g a)) :
    Proof Δ (has g a) := memTransport cg fa h

def relFixed (q : Aux.Rows.Test) : Proof Δ (fixed (relation q .one .zero)) :=
  NumberLift.rewrite (relationEq q Term.numeral Shape.literal).symmEq
    (Shape.fixedLit _ _ _)

def numFixed (q : Aux.Rows.Test) (hx : Proof Δ (NumberLift.term x)) (hy : Proof Δ (NumberLift.term y)) :
    Proof Δ (fixed (number q x y)) := by
  cases q with
  | equality => exact NumberLift.same hx hy
  | membership => exact NumberLift.less hx hy

def side (rev : Bool) (a : Term n) := pick rev a (deny a)
def seats (rev : Bool) (q : Aux.Rows.Test) (x y g : Term n) :=
  cons (rep x .one) (cons (rep y .zero) (cons (side rev (relation q .one .zero)) g))
def closeTree (rev : Bool) (q : Aux.Rows.Test) (x y g : Term n) :=
  let h := seats rev q x y g
  Local.resolve rev (rep x .one) (rep y .zero) (relation q .one .zero) (number q x y) h
    (Shape.Compare.tree q x y .one .zero h)

def sideFixed (rev : Bool) (fa : Proof Δ (fixed a)) : Proof Δ (fixed (side rev a)) := by
  cases rev
  · exact fa
  · exact NumberLift.neg fa

include S T B in
def close (rev : Bool) (q : Aux.Rows.Test) (z : Term n)
    (cg : Proof Δ (canonical g)) (hx : Proof Δ (NumberLift.term x)) (hy : Proof Δ (NumberLift.term y))
    (haveNum : Proof Δ (present g (side (!rev) (number q x y)))) :
    Proof Δ (proofAt P z (seats rev q x y g) (closeTree rev q x y g)) := by
  have m := ofRaw cg (sideFixed (!rev) (numFixed q hx hy)) haveNum
  have r := pairCtx (repFixed hx .one) (pairCtx (repFixed hy .zero)
    (pairCtx (sideFixed rev (relFixed q)) cg))
  have p := Shape.Compare.proof S T B q .one .zero z r hx hy
  refine Local.resolveAt S rev (Local.head _ _) (Local.tail _ (Local.head _ _)) ?_ ?_ p
  · cases rev
    · exact Local.tail _ (Local.tail _ (Local.head _ _))
    · exact Local.tail _ (Local.tail _ (Local.tail _ m))
  · cases rev
    · exact Local.tail _ (Local.tail _ (Local.tail _ m))
    · exact Local.tail _ (Local.tail _ (Local.head _ _))

end Shell
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
