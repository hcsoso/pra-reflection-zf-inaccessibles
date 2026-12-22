import TimeTravelZF.CertificateScanTableFrame

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {i j x y z : Term n}
set_option maxHeartbeats 600000
set_option pp.maxSteps 330

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.UnaryRead (gateResult evaluate live)
open Script.Scan
variable {q : Program 3} {g : Term n}

open Dynamic.Session.Prune (branch negative)
open Inaccessible.Induction.Transfer.Index (legacy)
variable {a b outer : Program 3}

def switches (x y : Term n) :=
  let e := Formula.eq (TreeScan.choose x y) .one
  Formula.conj (.imp (.eq x .one) e) (.imp e (.imp (Formula.eq y .one).neg (.eq x .one)))

def switchesProof (x y : Term n) : Proof [] (switches x y) := by
  refine .conjIntro (.impIntro (firstChoice y assumeEq)) (.impIntro (.impIntro ?_))
  refine TreeScan.chooseCases (x := x) (y := y) (.logical (.premise (.succ .zero)))
    (.impIntro (.logical (.premise .zero))) ?_
  exact .impIntro (.absurd (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def switchAt (gt : 3 < slot.arity) (x y : Term n) : Procedure slot Δ (switches x y) := by
  let A : Formula 2 := switches (.var 0) (.var 1)
  let σ : Fin 2 → Term n := Fin.cases x (Fin.cases y Fin.elim0)
  have b : Slot.formulaPeak A < 4 := by decide
  have r : Procedure slot Δ (A.subst σ) := .fixed σ (switchesProof _ _) (Nat.lt_of_lt_of_le b gt)
  simp only [A,switches,TreeScan.choose,requireOne,Formula.neg,Formula.subst,Term.subst_ternary,
    Term.subst_binary,Term.subst_zero,Term.subst_one,Term.subst] at r
  exact r

def leftBranch (gt : 3 < slot.arity)
    (off : Procedure slot Δ (TreeScan.enabled b q x g).neg)
    (hit : Procedure slot Δ (TreeScan.enabled (eitherP a b) q x g)) :
    Procedure slot Δ (TreeScan.enabled a q x g) := by
  have eq := Procedure.chainEq gt (Procedure.symm gt (.small gt (branch a b q x))) hit.conjRight
  exact join gt hit.conjLeft (((switchAt gt _ _).conjRight.impElim eq).impElim
    (negative gt off hit.conjLeft))

def enterLaw (x g y : Term n) :=
  Formula.imp (.eq (TreeScan.ctx x) g) (.imp (.eq y .one) (.eq (gateResult x g y) .one))

def enterProof (x g y : Term n) : Proof [] (enterLaw x g y) :=
  .impIntro (.impIntro (Dynamic.Session.UnaryRead.gatePass (.logical (.premise (.succ .zero))) assumeEq))

def enterAt (gt : 3 < slot.arity) (x g y : Term n) : Procedure slot Δ (enterLaw x g y) := by
  let A : Formula 3 := enterLaw (.var 0) (.var 1) (.var 2)
  let σ : Fin 3 → Term n := Fin.cases x (Fin.cases g (Fin.cases y Fin.elim0))
  have b : Slot.formulaPeak A < 4 := by decide
  have r : Procedure slot Δ (A.subst σ) := .fixed σ (enterProof _ _ _) (Nat.lt_of_lt_of_le b gt)
  simp only [A,enterLaw,gateResult,TreeScan.ctx,TreeScan.fields,hd,Formula.subst,Term.subst_ternary,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst] at r
  exact r

def enterScan (gt : 3 < slot.arity)
    (same : Procedure slot Δ (.eq (TreeScan.ctx x) g))
    (yes : Procedure slot Δ (TreeScan.accepted q x)) :
    Procedure slot Δ (TreeScan.provesAt q x g) :=
  .chainEq gt (.small gt (evaluate q x g))
    (((enterAt gt x g _).impElim same).impElim yes)

def legacyRow (q outer : Program 3) (x : Term n) :
    ArithmeticRow Δ (.eq (branchValue (legacy q) outer x) (.unary (TreeScan.scan q) x)) :=
  .unaryApp (TreeScan.scan q) (.project (input x (.unary (TreeScan.scan outer) (TreeScan.lhs x))
    (.unary (TreeScan.scan outer) (TreeScan.rhs x))) 0)

def inherited (gt : 3 < slot.arity)
    (h : Procedure slot Δ (TreeScan.enabled (legacy q) outer x g)) :
    Procedure slot Δ (TreeScan.provesAt q x g) :=
  enterScan gt h.conjLeft (.chainEq gt (.small gt (legacyRow q outer x).symmEq) h.conjRight)

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
