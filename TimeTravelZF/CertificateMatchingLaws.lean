import TimeTravelZF.CertificatePathDirect
import TimeTravelZF.CertificateMatchingMotion

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

namespace Matching
open Template (Row)
open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p j k : Term n}
set_option maxHeartbeats 1500000


open TreeScan
open Path.ArithmeticRead (directValid)
open Path (fromEnv packed component componentOk)
open AnswerCode.Route.Service (numeralStep)
variable {t z f : Term n}

def numbers (f : Term n) := Path.unary .rightCode (Path.unary Aux.Replay.Numeric.bindings f)
def extend (f a : Term n) := TupleSyntax.bin (program (extendFrame true)) f a

def numbersOk (h : Proof Δ (expression w f)) : Proof Δ (expression w (numbers f)) :=
  appOne .rightCode (appOne Aux.Replay.Numeric.bindings h)

def extendedOk (hf : Proof Δ (expression w f)) (ha : Proof Δ (expression w a)) :
    Proof Δ (expression w (extend f a)) := appTwo (extendFrame true) hf ha

def lookupOk (i : Term n) (h : Proof Δ (expression w f)) :
    Proof Δ (expression w (lookup i (numbers f))) :=
  appTwo getDefault (numbersOk h) (numeralOk _ _)

def headLaw : Proof (n := 3) [] (.imp (.eq (.var 2) (.var 1))
    (.eq (Env.get (Env.nums (Env.extended true (.var 0) (.var 1))) .zero) (.var 2))) :=
  .impIntro ((TreeScan.Library.Eval.readHead (.var 0) (.var 1)).eqTrans
    (Proof.symmEq (.logical (.premise .zero))))

def tailLaw : Proof (n := 5) []
    (.imp (.eq (Env.get (Env.nums (.var 0)) (.var 2)) (.var 3))
      (.imp (.eq (.var 4) (.var 3))
        (.eq (Env.get (Env.nums (Env.extended true (.var 0) (.var 1))) (.unary .succ (.var 2)))
          (.var 4)))) := by
  refine .impIntro (.impIntro ?_)
  have e := Env.extendEq (Δ := [Formula.eq (.var (n := 5) 4) (.var 3),
    .eq (Env.get (Env.nums (.var 0)) (.var 2)) (.var 3)]) true (.var 0) (.var 1)
  exact (Env.readMap e.conjRight (.unary .succ (.var 2))).eqTrans
    ((Env.next _ _ _).eqTrans (Proof.eqTrans (.logical (.premise (.succ .zero)))
      (Proof.symmEq (.logical (.premise .zero)))))

def headArgs (f a z : Term n) : Fin 3 → Term n :=
  Fin.cases f (Fin.cases a (Fin.cases z Fin.elim0))

def tailArgs (f a i t z : Term n) : Fin 5 → Term n :=
  Fin.cases f (Fin.cases a (Fin.cases (.unary Target.numerals i) (slots t z)))

def numeralBase : Proof Δ (.eq (.unary Target.numerals (.zero (n := n))) zeroCode) :=
  iterBase _ _

def changeIndex (x : Term n) (e : Proof Δ (.eq a b)) :
    Proof Δ (.eq (TupleSyntax.bin (program getDefault) x a) (TupleSyntax.bin (program getDefault) x b)) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode e (.refl _)))))

end Matching
end TimeTravelZF.Arithmetic.Certificate.ClaimCode