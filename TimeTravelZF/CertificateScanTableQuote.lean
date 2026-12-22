import TimeTravelZF.CertificateScanTableOverlay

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

def rightLaw (x y : Term n) :=
  Formula.imp (.eq y .one) (.eq (TreeScan.choose x y) .one)

def rightAt (gt : 3 < slot.arity) (x y : Term n) : Procedure slot Δ (rightLaw x y) := by
  let A : Formula 2 := rightLaw (.var 0) (.var 1)
  let σ : Fin 2 → Term n := Fin.cases x (Fin.cases y Fin.elim0)
  have b : Slot.formulaPeak A < 4 := by decide
  have pf : Proof [] A := .impIntro (secondChoice _ assumeEq)
  have r : Procedure slot Δ (A.subst σ) := .fixed σ pf (Nat.lt_of_lt_of_le b gt)
  simp only [A,rightLaw,TreeScan.choose,requireOne,Formula.subst,Term.subst_ternary,
    Term.subst_binary,Term.subst_zero,Term.subst_one,Term.subst] at r
  exact r

def quoteFacts (a : Program 3) (x g y z : Term n) :=
  Formula.conj (nonzeroTerm x) (.conj (.eq (TreeScan.ctx x) g) (.eq (.ternary a x y z) .one))

def quoted (space : Space slot) (q a : Program 3)
    (h : Procedure slot Δ (quoteFacts a x g
      (.unary (TreeScan.scan (overlay q a)) (TreeScan.lhs x))
      (.unary (TreeScan.scan (overlay q a)) (TreeScan.rhs x)))) :
    Procedure slot Δ (TreeScan.provesAt (overlay q a) x g) := by
  have gt := space.wide
  have e := openScan space (overlay q a) x h.conjLeft
  refine enterScan gt h.conjRight.conjLeft (.chainEq gt e (.chainEq gt
    (.small gt (branch (legacy q) a (overlay q a) x)) ?_))
  exact (rightAt gt _ _).impElim h.conjRight.conjRight

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
