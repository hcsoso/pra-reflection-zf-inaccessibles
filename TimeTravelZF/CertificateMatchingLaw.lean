import TimeTravelZF.CertificateMatchingCode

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


def law (j w g k p x y : Term n) :=
  let v := w
  Formula.imp (lower k j) (.imp (.conj (args w x y) (envOk v g)) (.imp (checked p v g (linksAt x y k))
    (checked (build j w g k p x y) v g (linksAt x y (remaining k j)))))

def start (w g k p x y : Term n) : Proof Δ (law .zero w g k p x y) := by
  refine .impIntro (.impIntro (.impIntro ?_))
  exact (mapOne (course Base.proofStep) (initial w g k p x y)).eqTrans
    (castLinks (.logical (.premise .zero)) (subZero k).symmEq)

def reduce (h : Proof Δ (lower k (.unary .succ j))) :
    Proof Δ (.eq (remaining k j) (.unary .succ (remaining k (.unary .succ j)))) :=
  ((zeroCases _).impElim (TreeScan.diffLive h)).eqTrans
    (mapOne .succ (subSucc k j).symmEq)

def step (ih : Proof Δ (law j w g k p x y)) : Proof Δ (law (.unary .succ j) w g k p x y) := by
  let v := w
  let A := lower k (.unary .succ j)
  let B := Formula.conj (args w x y) (envOk v g)
  let C := checked p v g (linksAt x y k)
  let Γ := C :: B :: A :: Δ
  have a : Proof Γ A := .logical (.premise (.succ (.succ .zero)))
  have b : Proof Γ B := .logical (.premise (.succ .zero))
  have c : Proof Γ C := .logical (.premise .zero)
  have h := PRA.under C (PRA.under B (PRA.under A ih))
  have e := ((h.impElim (withinPrev a)).impElim b).impElim c
  have r := peel b.conjLeft b.conjRight (castLinks e (reduce a))
  exact .impIntro (.impIntro (.impIntro
    ((mapOne (course Base.proofStep) (next j w g k p x y)).eqTrans r)))

def allSteps (j w g k p x y : Term n) : Proof Δ (law j w g k p x y) := by
  let A := law (.var (n := n+1) 0) (rise w) (rise g) (rise k) (rise p) (rise x) (rise y)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _)) (.imp (.eq _ _) (.eq _ _)))) ?_ ?_
    · simp only [A,law,args,expression,lower,remaining,envOk,checked,seq,linksAt,Term.subst_ternary,cons,
        Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,
        subBuild,dropRise,Term.subst,Fin.cases_zero]
      exact start _ _ _ _ _ _
    · simp only [A,law,args,expression,lower,remaining,envOk,checked,seq,linksAt,Term.subst_ternary,cons,
        atSuccessor,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,
        subBuild,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (step (j := .var 0) (w := rise w) (g := rise g) (k := rise k)
        (p := rise p) (x := rise x) (y := rise y) (.logical (.premise .zero)))
  simpa only [A,law,args,expression,lower,remaining,envOk,checked,seq,linksAt,Term.subst_ternary,cons,
    Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,
    subBuild,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim j h

end Matching
end TimeTravelZF.Arithmetic.Certificate.ClaimCode