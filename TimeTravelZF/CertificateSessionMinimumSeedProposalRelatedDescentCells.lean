import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentLive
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

open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Transfer Aux Aux.Replay
open Verify.Grammar (fixedLit)
open AddressCode (pack quoted)
open TreeSyntax (binary quote labelOk packOk cellOk)

def evaluateCell (shape opcode : Nat) (x g l r : Term n) :
    Proof Δ (.eq (Evaluation.raw (AddressCode.cell shape (AddressCode.label opcode x) g l r))
      (Route.cell opcode (.numeral shape) (Evaluation.raw x) (C g) (Evaluation.raw l) (Evaluation.raw r))) := by
  let a := AddressCode.label opcode x
  let s := Term.numeral (n := n) (program (Source.Quote.lit shape))
  have f := (ContextRead.app true a (pack g) (Δ := Δ)).eqTrans (mapTwo .pairCode (Opening.label opcode x) (.refl _))
  have h := (ContextRead.app true s (AddressCode.pair a (pack g)) (Δ := Δ)).eqTrans
    (mapTwo .pairCode (Opening.lit shape) f)
  exact (ContextRead.app false (AddressCode.pair s (AddressCode.pair a (pack g))) (AddressCode.pair l r)).eqTrans
    (mapTwo .nodeCode h (ContextRead.app true l r))

def syntaxCell (shape opcode : Nat) (g : Term n) (a₁ : Proof Δ (ok a)) (l₁ : Proof Δ (ok l)) (r₁ : Proof Δ (ok r)) :
    Proof Δ (ok (AddressCode.cell shape (AddressCode.label opcode a) g l r)) :=
  binary false (binary true (fixedLit shape) (binary true (labelOk opcode a₁) (packOk g))) (binary true l₁ r₁)

def proofMap (eg : Proof Δ (.eq g a)) (el : Proof Δ (.eq l b)) (h : Proof Δ (proofAt P z a b)) :
    Proof Δ (proofAt P z g l) :=
  .conjIntro (Verify.Grammar.move el h.conjLeft)
    (Opening.trans eg (mapOne lowerCode (ContextRead.move el)) h.conjRight)

def pushLive (h : Proof Δ (proofAt P z (cons a g) l)) :
    Proof Δ (live P z (cons (R a) (C g)) (Evaluation.lower l)) :=
  liveCtx (Opening.push a g).symmEq h.conjRight

def denyEq (a : Term n) : Proof Δ (.eq (R (deny a)) (deny (R a))) :=
  Opening.unary 8 (Consistency.form8 a)

def denyLive (h : Proof Δ (proofAt P z (cons (deny a) g) l)) :
    Proof Δ (live P z (deniedCtx (R a) (C g)) (Evaluation.lower l)) :=
  liveCtx (mapTwo .nodeCode (denyEq a).symmEq (.refl _)) (pushLive h)

def cutTree (a g l r : Term n) := AddressCode.cell 3 (AddressCode.label 2 (AddressCode.quoted a)) g l r
def clashTree (a g : Term n) := AddressCode.cell 0 (AddressCode.label 0 (AddressCode.quoted a)) g AddressCode.nil AddressCode.nil
def keepTree (a g l : Term n) := AddressCode.one 1 (pack a) g l
def doubleTree (a g l : Term n) := AddressCode.one 5 (AddressCode.quoted a) g l

variable (S : Opening.Supports .number P NumberLift.check)

def cut (u : Proof Δ (proofAt P z (cons a g) l)) (v : Proof Δ (proofAt P z (cons (deny a) g) r)) :
    Proof Δ (proofAt P z g (cutTree a g l r)) :=
  .conjIntro (syntaxCell 3 2 _ (quote _) u.conjLeft v.conjLeft)
    (Opening.trans (.refl _) ((mapOne lowerCode (evaluateCell 3 2 (AddressCode.quoted a) g l r)).eqTrans
      (lowerCut _ _ _ _)) (cutLive S (pushLive u) (denyLive v)))

def clash (u : Proof Δ (present (C g) (R a))) (v : Proof Δ (present (C g) (deny (R a)))) :
    Proof Δ (proofAt P z g (clashTree a g)) := by
  have e := (evaluateCell (Δ := Δ) 0 0 (AddressCode.quoted a) g AddressCode.nil AddressCode.nil).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode Verify.base Verify.base))
  exact .conjIntro (syntaxCell 0 0 _ (quote _) (fixedLit 0) (fixedLit 0))
    (Opening.trans (.refl _) ((mapOne lowerCode e).eqTrans (lowerLeaf _ _)) (clashLive S u v))

def keep (sub : Proof Δ (Travel.sub (C a) (C g))) (h : Proof Δ (proofAt P z a l)) :
    Proof Δ (proofAt P z g (keepTree a g l)) :=
  .conjIntro (cellOk _ (labelOk 1 (packOk _)) h.conjLeft)
    (Opening.trans (.refl _) ((mapOne lowerCode (Opening.cell 1 (pack a) g l)).eqTrans
      (lowerPass 1 (by decide) _ _ _)) (keepLive S sub h.conjRight))

def double (no : Proof Δ (present (C g) (deny (deny (R a))))) (h : Proof Δ (proofAt P z (cons a g) l)) :
    Proof Δ (proofAt P z g (doubleTree a g l)) :=
  .conjIntro (cellOk _ (labelOk 5 (quote _)) h.conjLeft)
    (Opening.trans (.refl _) ((mapOne lowerCode (Opening.cell 5 (AddressCode.quoted a) g l)).eqTrans
      (lowerNeg _ _ _)) (doubleLive S no (pushLive h)))

def fork (no : Proof Δ (present (C g) (deny (targetJoin (R a) (R b)))))
    (u : Proof Δ (proofAt P z (cons (deny a) g) l)) (v : Proof Δ (proofAt P z (cons (deny b) g) r)) :
    Proof Δ (proofAt P z g (Descend.fork a b g l r)) := by
  let x := AddressCode.pair (AddressCode.quoted a) (AddressCode.quoted b)
  have e := (evaluateCell (Δ := Δ) 2 4 x g l r).eqTrans
    (mapTwo .nodeCode (mapTwo .pairCode (.refl _) (mapTwo .pairCode
      (mapTwo .nodeCode (.refl _) (ContextRead.app true _ _)) (.refl _))) (.refl _))
  exact .conjIntro (syntaxCell 2 4 _ (binary true (quote _) (quote _)) u.conjLeft v.conjLeft)
    (Opening.trans (.refl _) ((mapOne lowerCode e).eqTrans (lowerSplitEq _ _ _ _ _))
      (splitLive S no (denyLive u) (denyLive v)))

def unpack (mem : Proof Δ (present (C g) (targetJoin (R a) (R b))))
    (u : Proof Δ (proofAt P z (cons a (cons b g)) l)) :
    Proof Δ (proofAt P z g (AddressCode.unpack a b g l)) :=
  .conjIntro (TreeSyntax.unpackOk _ _ _ u.conjLeft) (Opening.unpack .number S mem u.conjRight)
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer