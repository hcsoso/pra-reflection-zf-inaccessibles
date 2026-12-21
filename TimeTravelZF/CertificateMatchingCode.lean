import TimeTravelZF.CertificateMatchingAccess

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


def remaining (k j : Term n) := Term.binary .sub k j
def advance (j q w g k x y : Term n) :=
  row w g (linksAt x y (remaining k (.unary .succ j))) 4 q

def stepCode := TreeScan.Travel.Inputs.Test.term
  (advance (.var (n := 8) 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 6) (.var 7))
def machine := Program.recNat (.proj (3 : Fin 6)) stepCode
def params (w g k p x y : Term n) : Fin 6 → Term n :=
  Fin.cases w (Fin.cases g (Fin.cases k (Fin.cases p (slots x y))))
def build (j w g k p x y : Term n) :=
  Term.app machine (Fin.cases j (params w g k p x y))

def initial (w g k p x y : Term n) : Proof Δ (.eq (build .zero w g k p x y) p) :=
  (Proof.equation (.recZero (.proj 3) stepCode (params w g k p x y))).eqTrans
    (.equation (.proj 3 (params w g k p x y)))

theorem subAdvance {m : Nat} (σ : Fin n → Term m) :
    (advance j p w g k x y).subst σ =
    advance (j.subst σ) (p.subst σ) (w.subst σ) (g.subst σ) (k.subst σ) (x.subst σ) (y.subst σ) := by
  simp only [advance,row,seq,linksAt,remaining,Term.subst_ternary,cons,
    numberSubst,Term.subst_binary,Term.subst_unary]

def next (j w g k p x y : Term n) :
    Proof Δ (.eq (build (.unary .succ j) w g k p x y)
      (advance j (build j w g k p x y) w g k x y)) := by
  let σ : Fin 8 → Term n := Fin.cases j (Fin.cases (build j w g k p x y) (params w g k p x y))
  have e := TreeScan.Travel.Inputs.Test.termEq (Δ := Δ) σ
    (advance (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 6) (.var 7))
  rw [subAdvance] at e
  exact (Proof.equation (.recSucc (.proj 3) stepCode (params w g k p x y) j)).eqTrans e

theorem subBuild {m : Nat} (σ : Fin n → Term m) :
    (build j w g k p x y).subst σ =
    build (j.subst σ) (w.subst σ) (g.subst σ) (k.subst σ) (p.subst σ) (x.subst σ) (y.subst σ) := by
  unfold build
  rw [Term.subst]
  congr 1
  funext l
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))))))) l
  all_goals rfl

end Matching
end TimeTravelZF.Arithmetic.Certificate.ClaimCode