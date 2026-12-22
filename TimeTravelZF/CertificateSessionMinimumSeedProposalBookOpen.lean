import TimeTravelZF.CertificateSessionMinimumSeedProposalBookResult
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenInstance
import TimeTravelZF.BookBinders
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


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch
open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation renaming Scheme → NumericScheme
open Lowering
open Script.Scan
namespace Opening

namespace Specialize
open NumberLift (fixed canonical)
attribute [local irreducible] Arithmetic.Certificate.program
variable {a b g u t z l r w : Term n} {P : Program 2} {R₀ : NumericScheme}
structure Support (P : Program 2) (S : NumericScheme) where
  rule {n : Nat} {Δ : List (Formula n)} {k : Structural.Kind} {x : Term n} (z : Term n) :
    Proof Δ (Structural.condition k x) → Proof Δ (.eq (.binary P z x) .one)
  use {n : Nat} {Δ : List (Formula n)} {x : Term n} (z : Term n) :
    Proof Δ (.eq (.binary (RawUse.siteKey S) x (TreeScan.ctx x)) .one) →
    Proof Δ (.eq (.binary P z x) .one)

def checked (P : Program 2) (z g l : Term n) :=
  Formula.conj (TreeSyntax.ok l) (good P z g (Evaluation.lower l))

def openAt (j : Nat) (a w g l : Term n) :=
  AddressCode.one j (AddressCode.pair (AddressCode.quoted a) w) g l

def syntaxOk (j : Nat) (a g : Term n) (hw : Proof Δ (TreeSyntax.ok w)) (hl : Proof Δ (TreeSyntax.ok l)) :
    Proof Δ (TreeSyntax.ok (openAt j a w g l)) :=
  TreeSyntax.cellOk _ (TreeSyntax.labelOk _ (TreeSyntax.binary true (TreeSyntax.quote _) hw)) hl

def read (j : Nat) (g l : Term n) (ha : Proof Δ (fixed a)) (hw : Proof Δ (.eq (Evaluation.raw w) t)) :
    Proof Δ (.eq (Evaluation.raw (openAt j a w g l))
      (unaryCell j (Travel.pair a t) (C g) (Evaluation.raw l))) :=
  (cell j _ _ _).eqTrans (mapTwo .nodeCode (mapTwo .pairCode (.refl _) (mapTwo .pairCode
    (mapTwo .nodeCode (.refl _) ((ContextRead.app true _ _).eqTrans (mapTwo .pairCode ha hw))) (.refl _))) (.refl _))

def denied (g : Term n) (fb : Proof Δ (fixed b)) :
    Proof Δ (.eq (C (cons (tagTerm 8 b) g)) (deniedCtx b (C g))) :=
  (Opening.push _ _).eqTrans (mapTwo .nodeCode
    ((Opening.unary 8 (Consistency.form8 b)).eqTrans (mapTwo .nodeCode (.refl _) fb)) (.refl _))

def join (S : Support P R₀) (hc : Proof Δ (.eq (TreeScan.ctx l) (TreeScan.push b (C g))))
    (hl : Proof Δ (nonzeroTerm l)) (sl : Proof Δ (Route.holds P z l))
    (fb : Proof Δ (fixed b)) (hr : Proof Δ (good P z (cons (tagTerm 8 b) g) r)) :
    Proof Δ (good P z g (cutCell b (C g) l r)) := by
  have e := hr.conjRight.conjLeft.eqTrans (denied g fb)
  have top := S.rule z (k := .cut) (Structural.Build.cut hc e hl hr.conjLeft)
  exact .conjIntro (Structural.Build.positive _ _ _ _ _) (.conjIntro (cellContext _ _ _ _ _)
    (Route.binary P top sl hr.conjRight.conjRight))

def object (S : Support P R₀) (t : Term n) (cg : Proof Δ (canonical g))
    (ha : Proof Δ (fixed a)) (mem : Proof Δ (present g (TreeScan.Inst.denied a)))
    (fb : Proof Δ (fixed (TreeScan.Inst.result a t)))
    (child : Proof Δ (checked P z (cons (tagTerm 8 (TreeScan.Inst.result a t)) g) l)) :
    Proof Δ (checked P z g (openAt 7 a (.unary SourceProgram.literal t) g l)) := by
  let b := TreeScan.Inst.result a t
  have e := read 7 g l ha (Elevate.readLiteral t)
  have h := child.conjRight
  have ctx := h.conjRight.conjLeft.eqTrans (denied g fb)
  have m := presentTail b (memTransport cg (.refl _) mem)
  have hit := S.rule z (k := .inst) (Structural.Build.inst t m (presentHead b (C g)))
  have ok := Route.leaf P (j := 7) (by decide) hit
  refine .conjIntro (syntaxOk 7 _ _ (Verify.Grammar.literalOk t) child.conjLeft) ?_
  exact Opening.trans (.refl _) ((mapOne lowerCode e).eqTrans (TreeScan.Inst.lowerInstance ctx))
    (join S (cellContext _ _ _ _ _) (Structural.Build.positive _ _ _ _ _) ok fb h)

def number (S : Support P R₀) (cg : Proof Δ (canonical g))
    (ha : Proof Δ (fixed a)) (ht : Proof Δ (NumberLift.term t))
    (mem : Proof Δ (present g (tagTerm 8 (tagTerm 11 a))))
    (fb : Proof Δ (fixed (R₀.form a .zero t)))
    (child : Proof Δ (checked P z (cons (tagTerm 8 (R₀.form a .zero t)) g) l)) :
    Proof Δ (checked P z g (openAt 9 a (Consistency.num t) g l)) := by
  let b := R₀.form a .zero t
  have e := read 9 g l ha (w := Consistency.num t) (t := t) ht
  have h := child.conjRight
  have ctx := h.conjRight.conjLeft.eqTrans (denied g fb)
  have m := presentTail b (memTransport cg (.refl _) mem)
  have hit := S.use z (Use.accepts R₀ ha ht m (presentHead b (C g)))
  have ok := Route.leaf P (j := 9) (by decide) hit
  refine .conjIntro (syntaxOk 9 _ _ (TreeSyntax.numeric _ _) child.conjLeft) ?_
  exact Opening.trans (.refl _) ((mapOne lowerCode e).eqTrans (TreeScan.Library.Encode.lowerNum ctx))
    (join S (cellContext _ _ _ _ _) (Structural.Build.positive _ _ _ _ _) ok fb h)

end Specialize
end Opening
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
