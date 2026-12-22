import TimeTravelZF.CertificateSessionMinimumSeedProposalOuter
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
open MinimumFold.Pack.ContextCode (Batch Loop)
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}

def stage (i t : Term n) := post (.binary .sub (size t) i) t
def item (i t : Term n) := atHead (stage (.unary .succ i) t)

def cursor (lt : Proof Δ (lower (size t) i)) : Proof Δ (state i t) := by
  let A := Formula.imp (lower (size (rise t)) (.var 0)) (state (.var 0) (rise t))
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.conj (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,Formula.subst,lower,size,Term.subst_binary,Term.subst_unary,
        subState,dropRise,Term.subst,Fin.cases_zero]
      refine .impIntro (.conjIntro ?_ ?_)
      · exact (mapTwo Lists.append (preNil t) (suffixZero t)).eqTrans (catNil _)
      · exact (addZero _).eqTrans (mapOne Lists.size (suffixZero t))
    · simp only [A,atSuccessor,Formula.subst,lower,size,Term.subst_binary,Term.subst_unary,
        subState,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (CompileTerm.Checked.Cursor.advance (.logical (.premise .zero))
        (.impElim (.logical (.premise (.succ .zero))) (withinPrev (.logical (.premise .zero))))))
  have e := Proof.allElim i all
  simp only [A,Formula.instantiate,Formula.subst,lower,size,Term.subst_binary,Term.subst_unary,
    subState,dropRise,Term.subst,Fin.cases_zero] at e
  exact e.impElim lt

def stageZero (t : Term n) : Proof Δ (.eq (stage .zero t) .zero) :=
  (mapTwo Base.drop (subZero _) (.refl t)).eqTrans (atEnd (cursor (withinSelf _)))

def stageLast (t : Term n) : Proof Δ (.eq (stage (size t) t) t) :=
  (mapTwo Base.drop ((mapTwo .sub (.refl _) (addZero _).symmEq).eqTrans (subBound _ _))
    (.refl t)).eqTrans (suffixZero t)

def reverseBound (l : Proof Δ (lower (size t) (.unary .succ i))) :
    Proof Δ (lower (size t) (.unary .succ (.binary .sub (size t) (.unary .succ i)))) := by
  let j := Term.binary .sub (size t) (.unary .succ i)
  exact withinOf ((succAdd j i).eqTrans ((mapOne .succ (addComm _ _)).eqTrans
    ((succAdd i j).symmEq.eqTrans l)))

def stageNext (l : Proof Δ (lower (size t) (.unary .succ i))) :
    Proof Δ (.eq (stage (.unary .succ i) t) (cons (item i t) (stage i t))) := by
  have b := reverseBound l
  have a := splitPost b (cursor (withinPrev b))
  have e := suffixNext (i := .binary .sub (size t) (.unary .succ i)) (g := t) a
  exact a.eqTrans (mapTwo .nodeCode (.refl _) (e.symmEq.eqTrans
    (mapTwo Base.drop (posDiff l).symmEq (.refl _))))


end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer