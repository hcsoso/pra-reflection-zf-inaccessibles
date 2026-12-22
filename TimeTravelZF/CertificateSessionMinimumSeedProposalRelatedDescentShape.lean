import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentData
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

def kind (s : Term n) := TupleCode.first (TupleCode.first s)
def tag (s : Term n) (j : Nat) := Formula.eq (kind s) (.numeral j)
def checked (ok : Proof Δ (Bounds.inForm w x)) : Proof Δ (Uniform.admissible w x) := by
  let ρ := slots w x
  have l : Proof Δ (.eq (.app (.proj 0) ρ) w) := .equation (.proj 0 ρ)
  have r : Proof Δ (.eq (.app (.proj 1) ρ) x) := .equation (.proj 1 ρ)
  have u := unaryComp formulaArity _ ρ r
  have t := unaryComp .succ _ ρ (unaryComp .succ _ ρ l)
  have z : Proof Δ (.eq (.app (.zero 2) ρ) .zero) := .equation (.zero ρ)
  have e := ternaryComp .ifZero _ _ _ ρ u z
    (ternaryComp .ifZero _ _ _ ρ (binaryComp .sub _ _ ρ t u) z (constantAt 1 ρ))
  have a := passLive (y := .ternary .ifZero (.binary .sub (.unary .succ (.unary .succ w))
    (.unary formulaArity x)) .zero .one) (needLive ok)
  exact e.eqTrans (a.eqTrans (passLive (needLive (liveEq a ok))))

def shape (h : Proof Δ (data s)) :
    Proof Δ (.eq (TupleCode.first s) (cons (kind s) (arg s))) := by
  let x := TupleCode.first s
  have live := needLive (Bounds.initial h.conjLeft)
  have nz : Proof Δ (nonzeroTerm x) :=
    .impIntro (.impElim (PRA.under _ live)
      ((mapOne formulaArity (.logical (.premise .zero))).eqTrans (Bounds.nullEq Bounds.formRows)))
  have e := (PairRange.nonempty nz).symmEq
  exact e.eqTrans (mapTwo .nodeCode (headEq e).symmEq (restEq e).symmEq)

def shapeAt {j : Nat} (h : Proof Δ (data s)) (t : Proof Δ (tag s j)) :
    Proof Δ (.eq (TupleCode.first s) (cons (.numeral j) (arg s))) :=
  (shape h).eqTrans (mapTwo .nodeCode t (.refl _))

def bothAt (h : Proof Δ (data s)) (t : Proof Δ (tag s 2)) :
    Proof Δ (.eq (TupleCode.first s) (Translation.split (.numeral 2) (Descend.lhs s) (Descend.rhs s))) :=
  (shapeAt h t).eqTrans (mapTwo .nodeCode (.refl _) (PairRange.allPairs _).symmEq)

def tailLt (h : Proof Δ (data s)) :
    Proof Δ (Internal.lower (TupleCode.first s) (.unary .succ (arg s))) :=
  replaceBound (shape h).symmEq (.refl _) (rightBound _ _)
def lhsLt (h : Proof Δ (data s)) (t : Proof Δ (tag s 2)) :
    Proof Δ (Internal.lower (TupleCode.first s) (.unary .succ (Descend.lhs s))) :=
  replaceBound (bothAt h t).symmEq (.refl _) (Translation.lhsLt _ _ _)
def rhsLt (h : Proof Δ (data s)) (t : Proof Δ (tag s 2)) :
    Proof Δ (Internal.lower (TupleCode.first s) (.unary .succ (Descend.rhs s))) :=
  replaceBound (bothAt h t).symmEq (.refl _) (Translation.rhsLt _ _ _)

def negativeOk (h : Proof Δ (data s)) (t : Proof Δ (tag s 1)) :
    Proof Δ (Uniform.admissible (widthAt s) (arg s)) :=
  checked (Bounds.transport ((mapOne formulaArity (shapeAt h t)).eqTrans (Bounds.negativeArity _))
    (Bounds.initial h.conjLeft))
def pairOk (h : Proof Δ (data s)) (t : Proof Δ (tag s 2)) :
    Proof Δ (.conj (Uniform.admissible (widthAt s) (Descend.lhs s))
      (Uniform.admissible (widthAt s) (Descend.rhs s))) := by
  have a := Bounds.splitAt ((mapOne formulaArity (bothAt h t)).eqTrans (Bounds.andArity _ _))
    (Bounds.initial h.conjLeft)
  exact .conjIntro (checked a.conjLeft) (checked a.conjRight)
def binderOk (h : Proof Δ (data s)) (t : Proof Δ (tag s 3)) :
    Proof Δ (Uniform.admissible (.unary .succ (widthAt s)) (arg s)) :=
  checked (Bounds.childBound (Bounds.transport (mapOne formulaArity (shapeAt h t)) (Bounds.initial h.conjLeft)))

def anyTag (h : Proof Δ (data s)) :
    Proof Δ (.imp (tag s 0).neg (.imp (tag s 1).neg (.imp (tag s 2).neg (tag s 3)))) := by
  let A := (tag s 0).neg
  let B := (tag s 1).neg
  let C := (tag s 2).neg
  let D := (tag s 3).neg
  let Γ := D :: C :: B :: A :: Δ
  let k := kind s
  let l := Term.unary .pred k
  let r := Term.unary .pred l
  let u := Term.unary .pred r
  have e : Proof Γ (.eq k (.unary .succ l)) :=
    (zeroCases k).impElim (.logical (.premise (.succ (.succ (.succ .zero)))))
  have f : Proof Γ (.eq k (.unary .succ (.unary .succ r))) :=
    e.eqTrans (mapOne .succ ((zeroCases l).impElim (.impIntro
      (.impElim (.logical (.premise (.succ (.succ (.succ .zero)))))
        ((PRA.under _ e).eqTrans (mapOne .succ assumeEq))))))
  have g : Proof Γ (.eq k (.unary .succ (.unary .succ (.unary .succ u)))) :=
    f.eqTrans (mapOne .succ (mapOne .succ ((zeroCases r).impElim (.impIntro
      (.impElim (.logical (.premise (.succ (.succ .zero))))
        ((PRA.under _ f).eqTrans (mapOne .succ (mapOne .succ assumeEq))))))))
  have a := (zeroCases (Δ := Γ) u).impElim (.impIntro
    (.impElim (.logical (.premise (.succ .zero)))
      ((PRA.under _ g).eqTrans (mapOne .succ (mapOne .succ (mapOne .succ assumeEq))))))
  have b := PRA.under D (PRA.under C (PRA.under B (PRA.under A h)))
  have c := (shape b).eqTrans (mapTwo .nodeCode
    (g.eqTrans (mapOne .succ (mapOne .succ (mapOne .succ a)))) (.refl _))
  have impossible := (needLive (Bounds.initial b.conjLeft)).impElim
    ((mapOne formulaArity c).eqTrans (Bounds.overflow Bounds.formRows _ _))
  exact .impIntro (.impIntro (.impIntro (.impElim (.peirce (B := .falsum)) (.impIntro (.absurd impossible)))))
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer