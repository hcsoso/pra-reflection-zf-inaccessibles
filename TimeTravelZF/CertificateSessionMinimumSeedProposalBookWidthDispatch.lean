import TimeTravelZF.CertificateSessionMinimumSeedProposalBookWidthInner
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBinderWidth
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
variable {P : Program 2}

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
namespace Width
open ObjectWalk.DiagonalRead (accepts widthTest)
open Opening.Specialize (openAt)
variable {c f : Term n}


namespace AtomicProof
open BinderProof (Scoped zeroLe)
open Shell (inner matrix graphAt ex twiceCtx)
open Shape.Compare (bad equiv arrow relation)
open Shape.Compare.Local (pick resolve applyArrow useIff rejectPair)
open Terms (rep)



open Shell (testTag leftArg rightArg parsed tagOne)
def OperandWidth (M : Terms.Machine) :=
  ∀ {n : Nat} {Δ : List (Formula n)} {k x j g : Term n} (z f : Term n),
    Proof Δ (Bounds.inTerm k x) → Proof Δ (Internal.lower .one j) →
    Proof Δ (NumberLift.canonical g) → Proof Δ (Terms.args k (.numeral 2) g) →
    Proof Δ (wide (twoMore (sizeAt k z)) (Terms.run M x f k j g))

variable {M : Terms.Machine} (K : OperandWidth M)
include K in
def atom (rev : Bool) (q : Aux.Rows.Test) (z : Term n)
    (h : Proof Δ (data s)) (e : Proof Δ (.eq (TupleCode.first s) (Shell.syntaxAt q x y))) :
    Proof Δ (valid z s (Shell.atomTree M rev q (widthAt s) x y (localCtx s))) := by
  have p := h.conjRight.conjLeft
  have c := (Object.liftCtx _).impElim ((Object.liftCtx _).impElim p.conjLeft)
  have rows := Terms.startArgs p.conjRight.conjRight
  have ok := Shell.terms q h e
  have a := Terms.termFixed ok.conjLeft
  have b := Terms.termFixed ok.conjRight
  have u := K z (.numeral rev.toNat) ok.conjLeft (withinSelf .one) c rows
  have v := K z (.numeral rev.toNat) ok.conjRight (fitOfGap (zeroAdd .one)) c rows
  have lt := twoSlots (Δ := Δ) (sizeAt (widthAt s) z)
  have w := terminal rev q (twiceCtx (localCtx s)) a b lt
  cases rev
  · exact twoRead _ _ (linkRead _ _ _ _ (representation a lt) (representation b (zeroLe lt)) u v w)
  · have mat := matrixAt q z h.conjLeft e ok.conjLeft ok.conjRight
    have parts := separate mat
    have right := separate parts.2
    exact twoGive _ mat a b (linkGive _ _ _ parts.1 right.1 right.2 u v w)

def transport (e : Proof Δ (.eq a b)) (h : Proof Δ (valid z s b)) : Proof Δ (valid z s a) :=
  WidthScan.change (mapOne lowerCode (ContextRead.move e.symmEq)) (.refl _) h

include K in
def orient (q : Aux.Rows.Test) (z : Term n) (h : Proof Δ (data s))
    (e : Proof Δ (.eq (TupleCode.first s) (Shell.syntaxAt q (leftArg s) (rightArg s)))) :
    Proof Δ (valid z s (Shell.branch M q s)) := by
  refine Orient.split (.eq (flag s) .zero) ?_ ?_
  · exact transport (Driver.chooseZero assumeEq _ _)
      (atom K false q z (PRA.under _ h) (PRA.under _ e))
  · exact transport (Driver.chooseLive (.logical (.premise .zero)) _ _)
      (atom K true q z (PRA.under _ h) (PRA.under _ e))

include K in
def step (z : Term n) (h : Proof Δ (data s)) (t : Proof Δ (tag s 0)) :
    Proof Δ (valid z s (Shell.dispatch M s)) := by
  refine Orient.split (.eq (testTag s) .zero) ?_ ?_
  · have e : Proof (.eq (testTag s) .zero :: Δ) (.eq (testTag s) .zero) := assumeEq
    have p := PRA.under (.eq (testTag s) .zero) h
    exact transport (Driver.chooseZero e _ _)
      (orient K .equality z p (parsed .equality p (PRA.under _ t) e))
  · have e : Proof (nonzeroTerm (testTag s) :: Δ) (nonzeroTerm (testTag s)) := .logical (.premise .zero)
    have p := PRA.under (nonzeroTerm (testTag s)) h
    have q := PRA.under (nonzeroTerm (testTag s)) t
    exact transport (Driver.chooseLive e _ _)
      (orient K .membership z p (parsed .membership p q (tagOne p q e)))


def certified (w : OperandWidth Terms.machine) : Atomic Shell.program := by
  intro n Δ s z h t
  unfold Shell.program
  rw [Shell.dispatchSub]
  exact step w z h t

end AtomicProof
end Width
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
