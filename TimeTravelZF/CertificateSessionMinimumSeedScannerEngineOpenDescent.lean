import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineOpenCheck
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
def sizeAt (k z : Term n) := Term.binary .add (.unary .succ k) z
def valid (z s v : Term n) := WidthScan.valid (Evaluation.lower v) (sizeAt (widthAt s) z)

def change (e : Proof Δ (.eq x y)) (h : Proof Δ (accepts d y)) : Proof Δ (accepts d x) :=
  (mapTwo widthTest (.refl _) e).eqTrans h

def view (i z : Term n) (ok : Proof Δ (Uniform.admissible k x)) :
    Proof Δ (accepts (sizeAt k z) (R (Descend.view i k x))) := by
  have lt := fitOfGap (Δ := Δ) (Proof.refl (sizeAt k z))
  refine change (viewFixed i ok) (ObjectRoom.Checked.atWidth (ObjectRoom.Checked.extend lt ?_))
  refine Orient.split (.eq i .zero) ?_ ?_
  · exact ObjectRoom.move (Driver.chooseZero assumeEq _ _) (ObjectRoom.move
      (unaryComp (Source.render ZF.Bisimulation.templates) _ (slots k x) (.refl (Quote.Expose.body k x)))
      (EmbeddedRoom.render (BodyInduction.Scope.body (PRA.under _ ok))))
  · exact ObjectRoom.move (Driver.chooseLive (.logical (.premise .zero)) _ _)
      (ObjectRoom.larger (ObjectRoom.Signed.read (PRA.under _ ok)).conjLeft)

def child {i : Term n} (h : Proof Δ (valid z (Descend.frame x i k g) v)) :
    Proof Δ (WidthScan.valid (Evaluation.lower v) (sizeAt k z)) :=
  WidthScan.change (.refl _) (mapTwo .add (mapOne .succ
    (headEq (restEq (restEq (.refl (cons x (cons i (cons k g)))))))) (.refl _)) h

def double (a g : Term n) (fit : Proof Δ (accepts d (R a)))
    (sub : Proof Δ (WidthScan.valid (Evaluation.lower l) d)) :
    Proof Δ (WidthScan.valid (Evaluation.lower (doubleTree a g l)) d) :=
  WidthScan.change ((mapOne lowerCode (Opening.cell 5 (AddressCode.quoted a) g l)).eqTrans
    (lowerNeg _ _ _)).symmEq (.refl _) (WidthScan.cut fit sub
      (WidthScan.terminal (j := 0) _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)))

def fork (a b g : Term n) (fa : Proof Δ (accepts d (R a))) (fb : Proof Δ (accepts d (R b)))
    (u : Proof Δ (WidthScan.valid (Evaluation.lower l) d)) (v : Proof Δ (WidthScan.valid (Evaluation.lower r) d)) :
    Proof Δ (WidthScan.valid (Evaluation.lower (Descend.fork a b g l r)) d) := by
  let x := AddressCode.pair (AddressCode.quoted a) (AddressCode.quoted b)
  have e := (evaluateCell (Δ := Δ) 2 4 x g l r).eqTrans
    (mapTwo .nodeCode (mapTwo .pairCode (.refl _) (mapTwo .pairCode
      (mapTwo .nodeCode (.refl _) (ContextRead.app true _ _)) (.refl _))) (.refl _))
  exact WidthScan.change ((mapOne lowerCode e).eqTrans (lowerSplitEq _ _ _ _ _)).symmEq (.refl _)
    (WidthScan.cut fa (WidthScan.cut fb (WidthScan.terminal (j := 4) _ _ _ _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide)) (WidthScan.keep v)) u)

def linkNeg (h : Proof Δ (data s)) (t : Proof Δ (tag s 1)) (u : Proof Δ (valid z (nextNeg s) v)) :
    Proof Δ (valid z s (Descend.combineNeg s v)) :=
  double _ _ (view (Descend.reverseFlag s) _ (negativeOk h t)) (child u)

def linkPair (h : Proof Δ (data s)) (t : Proof Δ (tag s 2))
    (u : Proof Δ (valid z (nextConj s (Descend.lhs s)) v))
    (q : Proof Δ (valid z (nextConj s (Descend.rhs s)) w)) :
    Proof Δ (valid z s (Descend.combineConj s v w)) :=
  Opening.Width.unpack _ _ _ (fork _ _ _ (view (Descend.reverseFlag s) _ (pairOk h t).conjLeft)
    (view (Descend.reverseFlag s) _ (pairOk h t).conjRight) (child u) (child q))

end Width
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
