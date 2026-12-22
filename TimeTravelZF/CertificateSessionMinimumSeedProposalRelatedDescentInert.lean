import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentShapeBook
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
open Elevate (joinMap tagMap)
open NumberLift (lifted action)
namespace Inert

open BodyInduction (Closed holds)
open Quote.Embed (embedded translated image imageRead)
open TreeScan.Rename (embedAtom substituteTemplate)
open ZF.Bisimulation (templates same_scoped)

def fixed (x : Term n) := Formula.eq (lifted x .zero) x
def rewrite (e : Proof Δ (.eq x y)) (h : Proof Δ (fixed y)) : Proof Δ (fixed x) :=
  (mapTwo (Indexed.scan NumberLift.action) e (.refl .zero)).eqTrans (h.eqTrans e.symmEq)
def test : Program 2 := Test.code (fixed (embedded (.var (n := 2) 1)))
theorem sub (z x : Term n) :
    (fixed (embedded (.var 1))).subst (slots z x) = fixed (embedded x) := by
  simp only [fixed,NumberLift.lifted,embedded,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  rfl
def give (z : Term n) (h : Proof Δ (fixed (embedded x))) : Proof Δ (holds test z x) := by
  rw [← sub z] at h
  exact (Test.correct _ (.eq _ _)).give h
def take (h : Proof Δ (holds test z x)) : Proof Δ (fixed (embedded x)) := by
  rw [← sub z]
  exact (Test.correct _ (.eq _ _)).take h

def neg (h : Proof Δ (fixed x)) : Proof Δ (fixed (deny x)) :=
  (NumberLift.lift8 _ _).eqTrans (tagMap 8 h)
def conj (h : Proof Δ (fixed x)) (k : Proof Δ (fixed y)) : Proof Δ (fixed (targetJoin x y)) :=
  (NumberLift.lift9 _ _ _).eqTrans (joinMap 9 h k)
def obj (h : Proof Δ (fixed x)) : Proof Δ (fixed (tagTerm 10 x)) :=
  (NumberLift.lift10 _ _).eqTrans (tagMap 10 h)

def closed : Closed test where
  eq z x y := give z (rewrite (embedAtom 0 (by decide) x y) (NumberLift.low 0 (by decide) _ _))
  mem z x y := give z (rewrite (embedAtom 1 (by decide) x y) (NumberLift.low 1 (by decide) _ _))
  neg h := give _ (rewrite (embedNeg _) (neg (take h)))
  conj h k := give _ (rewrite (embedJoin _ _) (conj (take h) (take k)))
  ex h := give _ (rewrite (embedExists _) (obj (take h)))

def least (x : Term n) : Proof Δ (fixed (.unary AuxCode.least x)) := by
  let σ : Fin 1 → Term n := Fin.cases x Fin.elim0
  have e := take (imageRead (Quote.Embed.Least.closed (image closed) (Δ := Δ) .zero x))
  have a := unaryComp (Source.render templates) EmbeddedCode.leastZF σ (Δ := Δ) (.refl _)
  exact rewrite (a.eqTrans (renderOpen _)) e

def matrix (h : Proof Δ (Uniform.admissible a b)) : Proof Δ (fixed (.binary AuxCode.matrix a b)) := by
  have e := take (translated closed .zero h)
  have l := unaryComp (Source.render templates) _ (slots a b) (Δ := Δ)
    (.refl (Quote.Expose.body a b))
  exact rewrite (l.eqTrans (renderOpen _)) e

def same (x y : Term n) : Proof Δ (fixed (.unary AuxCode.same (pair x y))) := by
  let v := Term.unary (Source.atomP ZF.Bisimulation.same) (pair x y)
  have p : Proof Δ (holds test .zero v) := BodyInduction.move
    (substituteTemplate _ same_scoped x y) (Quote.Embed.fixed closed _ _ _)
  let σ : Fin 1 → Term n := Fin.cases (pair x y) Fin.elim0
  have a : Proof Δ (.eq (.unary AuxCode.same (pair x y)) (embedded v)) :=
    unaryComp TriggerKeys.embedCode _ σ (.refl _)
  exact rewrite a (take p)

def start (x : Term n) : Proof Δ (.eq (.unary LiftNumber.number x) (lifted x .zero)) :=
  binaryComp (Indexed.scan NumberLift.action) (.proj 0) (.zero 1) (Fin.cases x Fin.elim0)
    (.equation (.proj 0 _)) (.equation (.zero _))

def transport (h : Proof Δ (NumberLift.fixed x)) :
    Proof Δ (.eq (.unary LiftNumber.obj x) (.unary Commute.targetLift x)) :=
  (Object.up h).symmEq.eqTrans ((Elevate.closed x).eqTrans (mapOne Commute.targetLift h))

def leastStep (x : Term n) : Proof Δ (.eq (.unary LiftNumber.obj (.unary AuxCode.least x))
    (.unary AuxCode.least (.unary .succ x))) := by
  have move : ∀ t : Term n, Proof Δ (.eq (.unary AuxCode.least t)
      (TreeScan.rendered (Quote.Embed.Least.symbol t))) := fun t =>
    unaryComp (Source.render templates) EmbeddedCode.leastZF (Fin.cases t Fin.elim0) (.refl _)
  exact (transport (NumberLift.least x)).eqTrans
    ((mapOne Commute.targetLift (move x)).eqTrans ((Quote.Embed.Least.step x).eqTrans (move _).symmEq))
end Inert
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer