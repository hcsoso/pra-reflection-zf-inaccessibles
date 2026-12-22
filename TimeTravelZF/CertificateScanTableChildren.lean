import TimeTravelZF.CertificateScanTableBack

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

def distance {d : Term n} (e : Proof Δ (.eq i (.binary .add d (.unary .succ j)))) :
    Proof Δ (earlier i j) := by
  have diff := (mapTwo .sub e (.refl (.unary .succ j))).eqTrans (cancelAdd _ _)
  exact (mapTwo .sub (e.eqTrans (addComm _ _)) diff).eqTrans (cancelAdd _ _)

def children (h : Proof Δ (nonzeroTerm x)) :
    Proof Δ (.conj (earlier x (TreeScan.lhs x)) (earlier x (TreeScan.rhs x))) := by
  let l := TreeScan.lhs x
  let r := TreeScan.rhs x
  have outer := (TreeScan.rebuild h).symmEq.eqTrans (nodeRightGap (hd x) (.binary .pairCode l r))
  exact .conjIntro
    (distance (TreeScan.descend outer ((nodeEq l r).symmEq.eqTrans (nodeGap l r))))
    (distance (TreeScan.descend outer ((nodeEq l r).symmEq.eqTrans (nodeRightGap l r))))

def result (x g y : Term n) :=
  Formula.imp (.eq (gateResult x g y) .one) (.conj (.eq (TreeScan.ctx x) g) (.eq y .one))

def resultProof (x g y : Term n) : Proof [] (result x g y) := by
  have h : Proof [Formula.eq (gateResult x g y) .one] (.eq (gateResult x g y) .one) := assumeEq
  have a := acceptZero h
  have b := acceptZero (Proof.conjRight a)
  exact .impIntro (.conjIntro ((contextEq x).symmEq.eqTrans
    (bothSubZero (.conjLeft a) (.conjLeft b))) (.conjRight b))

def dataLaw (x g y : Term n) :=
  Formula.conj (result x g y)
    (.imp (nonzeroTerm x) (.conj (.conj (earlier x (TreeScan.lhs x)) (earlier x (TreeScan.rhs x)))
      (.eq (.ternary .ifZero x .zero y) y)))

def dataProof (x g y : Term n) : Proof [] (dataLaw x g y) := by
  have liveX : Proof [nonzeroTerm x] (nonzeroTerm x) := .logical (.premise .zero)
  have eq := Proof.impElim (zeroCases x) liveX
  exact .conjIntro (resultProof _ _ _) (.impIntro (.conjIntro (children liveX)
    ((mapThree .ifZero eq (.refl .zero) (.refl y)).eqTrans (succBranch _ _ _))))

def geometry : Formula 3 := dataLaw (.var 0) (.var 1) (.var 2)
structure Space (s : Slot 2) : Prop extends Room s where
  shape : Slot.formulaPeak geometry < s.arity

def dataAt (space : Space slot) (x g y : Term n) : Procedure slot Δ (dataLaw x g y) := by
  let σ : Fin 3 → Term n := Fin.cases x (Fin.cases g (Fin.cases y Fin.elim0))
  have p : Procedure slot Δ (geometry.subst σ) := .fixed σ (dataProof _ _ _) space.shape
  simp only [geometry,dataLaw,result,gateResult,nonzeroTerm,Formula.neg,earlier,TreeScan.ctx,
    TreeScan.fields,TreeScan.lhs,TreeScan.rhs,hd,tl,Formula.subst,Term.subst_ternary,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst] at p
  exact p

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
