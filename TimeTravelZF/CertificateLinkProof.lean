import TimeTravelZF.CertificateLink

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

open TreeScan.Travel.Inputs.Archive.Links (compatible sourceF)
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open Pattern (index up)
open Inaccessible.Induction.NumericBridge (quoted)

open TreeScan.Travel (fst snd)
open Target (unaryEq binaryEq)

def baseOk (w : Term n) : Proof Δ (well w (.numeral base)) := by
  let t := Base.Equations.literal
  have e := (nodeNumeral (Δ := Δ) 1 (node t t)).eqTrans
    (mapTwo .nodeCode (.refl _) (nodeNumeral _ _))
  exact Translation.moveWell e (equalsOk (literalOk _) (literalOk _))

namespace PairScope

def pairWidth (w : Term n) := Term.unary .succ (.unary .succ w)

def room (w : Term n) : Proof Δ (lower (pairWidth w) (.numeral 2)) := by
  have z : Proof Δ (lower (.unary .succ w) .one) :=
    withinOf ((succAdd .zero w).eqTrans (mapOne .succ (zeroAdd w)))
  exact TreeScan.incBound z

def frameOk (w : Term n) : Proof Δ (expression (pairWidth w) (.numeral frameBase)) := by
  refine moveExpr (AnswerCode.exprEq (TreeScan.Env.nums (.var (n := 2) 1)))
    (Pattern.exprProof _ ?_ _)
  intro j
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)) j
  · exact variableOk (withinPrev (room w))
  · exact variableOk (room w)

def nextLink (h : Proof Δ (well (pairWidth w) (.unary linkP i))) :
    Proof Δ (well (pairWidth w) (.unary linkP (.unary .succ i))) := by
  let xs := Scan.slots i (.unary linkP i)
  have j : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have r : Proof Δ (.eq (.app (.proj 1) xs) (.unary linkP i)) := .equation (.proj 1 xs)
  have f := Assembly.binaryAt (program getDefault) (constantAt frameBase xs)
    (unaryComp Target.numerals _ xs j)
  have t := binaryComp read _ (.zero 2) xs j (.equation (.zero xs))
  have e := wrapAt 2 (pairAt (wrapAt 1 (pairAt f t)) r)
  exact Translation.moveWell ((iterStep base linkStep i).eqTrans e)
    (andOk (equalsOk (appTwo getDefault (frameOk w) (numeralOk _ _))
      (readOk i (withinPrev (room w)))) h)

def linksOk (w i : Term n) : Proof Δ (well (pairWidth w) (.unary linkP i)) := by
  let A := well (rise (pairWidth w)) (.unary linkP (.var 0))
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,well,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_one,
        Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact Translation.moveWell (iterBase base linkStep) (baseOk _)
    · simp only [A,well,atSuccessor,Formula.subst,Term.subst_binary,Term.subst_one,
        Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      simp only [pairWidth,rise,Term.rename_unary]
      exact .impIntro (nextLink (w := rise w) (.logical (.premise .zero)))
  simpa only [A,well,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_one,
    Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

end PairScope

def room (w : Term n) : Proof Δ (lower (inner w) (.numeral 3)) :=
  TreeScan.incBound (PairScope.room w)

def frameOk (w : Term n) : Proof Δ (expression (inner w) (.numeral frameBase)) :=
  PairScope.frameOk (.unary .succ w)

def nextLink (h : Proof Δ (well (inner w) (.unary linkP i))) :
    Proof Δ (well (inner w) (.unary linkP (.unary .succ i))) :=
  PairScope.nextLink (w := .unary .succ w) h

def linksOk (w i : Term n) : Proof Δ (well (inner w) (.unary linkP i)) :=
  PairScope.linksOk (.unary .succ w) i

def checksOk (w x : Term n) : Proof Δ (well (inner w) (.unary checks x)) :=
  Translation.moveWell
    (unaryComp linkP Uniform.arityP (Fin.cases x Fin.elim0) (.refl _))
    (linksOk w _)

end TimeTravelZF.Arithmetic.Certificate.ClaimCode