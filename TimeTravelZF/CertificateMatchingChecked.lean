import TimeTravelZF.CertificateMatchingVerify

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

namespace Rebuild
variable {q : Term n}

def law (j w g f y a k p : Term n) := Formula.imp (lower k j)
  (.imp (input w g f y a k p) (checked (build j w g f y a k p) w g (target f y a j)))

def start (w g f y a k p : Term n) : Proof Δ (law .zero w g f y a k p) :=
  .impIntro (.impIntro (atStart (.logical (.premise .zero))))

def advance (ih : Proof Δ (law j w g f y a k p)) : Proof Δ (law (.unary .succ j) w g f y a k p) := by
  let A := lower k (.unary .succ j)
  let B := input w g f y a k p
  have lt : Proof (B :: A :: Δ) A := .logical (.premise (.succ .zero))
  have h : Proof (B :: A :: Δ) B := .logical (.premise .zero)
  have old := ((PRA.under B (PRA.under A ih)).impElim (withinPrev lt)).impElim h
  exact .impIntro (.impIntro (atStep (.conjIntro h (.conjIntro lt old))))

def verify (j w g f y a k p : Term n) : Proof Δ (law j w g f y a k p) := by
  let A := law (.var (n := n+1) 0) (rise w) (rise g) (rise f) (rise y) (rise a) (rise k) (rise p)
  have r : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp (.conj (.eq _ _) (.conj (.eq _ _)
      (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))) (.eq _ _))) ?_ ?_
    · simp only [A,law,lower,checked,seq,cons,Formula.instantiate,Formula.subst,
        subBuild,subInput,subTarget,Term.subst_binary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact start w g f y a k p
    · simp only [A,law,lower,checked,seq,cons,atSuccessor,Formula.subst,
        subBuild,subInput,subTarget,Term.subst_binary,Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (j := .var 0) (w := rise w) (g := rise g) (f := rise f)
        (y := rise y) (a := rise a) (k := rise k) (p := rise p) (.logical (.premise .zero)))
  simpa only [A,law,lower,checked,seq,cons,Formula.instantiate,Formula.subst,
    subBuild,subInput,subTarget,Term.subst_binary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
    using Proof.allElim j r

/-- Pack the witness and certify the full extended list of slot equations.
Even an empty source contributes the witness equation at index zero. -/
def extendAll (ctx : Proof Δ (envOk w g))
    (hf : Proof Δ (expression w f)) (hy : Proof Δ (expression w y))
    (ha : Proof Δ (expression w a)) (h : Row Δ w g (linksAt (numbers f) y k)) :
    Row Δ w g (target f y a k) := by
  have le : Proof Δ (lower k k) := withinOf (addZero k)
  exact ⟨_,((verify k w g f y a k h.code).impElim le).impElim
    (.conjIntro ctx (.conjIntro hf (.conjIntro hy (.conjIntro ha h.check))))⟩

def extendTo (ctx : Proof Δ (envOk w g))
    (hf : Proof Δ (expression w f)) (hy : Proof Δ (expression w y))
    (ha : Proof Δ (expression w a)) (h : Row Δ w g (linksAt (numbers f) y k))
    (le : Proof Δ (lower (.unary .succ k) i)) :
    Row Δ w g (linksAt (numbers (extend f a)) (packed a y) i) :=
  suffix (extended hf hy ha) ctx (extendAll ctx hf hy ha h) le

end Rebuild

end Matching
end TimeTravelZF.Arithmetic.Certificate.ClaimCode