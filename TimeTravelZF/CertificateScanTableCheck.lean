import TimeTravelZF.CertificateScanTableValue

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.Bridge
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan Script.Scan
open Slot (compiled peak termPeak formulaPeak)
open ScannerCode (fixedP)
variable {n m : Nat} {Δ : List (Formula n)} {S T : Slot n}
variable {p q : Program 3} {z : Term n}
set_option maxHeartbeats 500000
set_option pp.maxSteps 310

open Template (pairMove)
open Pattern (Slots)
variable {x g : Term m}

def enabledEq (σ : Slots n m) (s : NodeFits S x g) (t : NodeFits T x g)
    {a b : Program 3} (test : Proof Δ (.eq (S.code a) (T.code b)))
    (e : Proof Δ (.eq (S.code p) (T.code q))) :
    Proof Δ (.eq (S.form σ (TreeScan.enabled a p x g)) (T.form σ (TreeScan.enabled b q x g))) := by
  have ctx := (S.staticForm (Δ := Δ) σ _ s.context).symmEq.eqTrans (T.staticForm σ _ t.context)
  exact pairMove 2 ctx (pairMove 1 (valueEq (σ 0) s t test e)
    (unchanged (σ 0) .one (Nat.lt_of_lt_of_le (by change 0 < 4; decide : termPeak (.one (n := m)) < 4) s.wide)
      (Nat.lt_of_lt_of_le (by change 0 < 4; decide : termPeak (.one (n := m)) < 4) t.wide)))

def minusA := sub.apply₂ (TreeScan.contextOf.apply₁ (.proj (n := 2) 0)) (.proj 1)
def minusB := sub.apply₂ (.proj 1) (TreeScan.contextOf.apply₁ (.proj (n := 2) 0))

structure GateFits (S : Slot n) : Prop extends Fits S where
  minus : peak minusA < S.arity
  reverse : peak minusB < S.arity

def checkWord (z : Term n) :=
  let zero := fixedP (.zero 2)
  let branch := GateCode.threeArgs (fixedP ifZero)
  branch (fixedP minusA)
    (branch (fixedP minusB) (PathCode.unary (ScannerCode.scan z) (fixedP (.proj (n := 2) 0))) zero) zero

def checkCode (s : GateFits S) (h : compiled S Δ z p) :
    compiled S Δ (checkWord z) (TreeScan.checkAt p) := by
  have gt := s.wide
  have z0 := Slot.compiled.fixed (slot := S) (Δ := Δ) (.zero 2)
    (Nat.lt_trans (by decide : 0 < 3) gt)
  exact .three gt (.fixed _ s.branch) (.fixed _ s.minus)
    (.three gt (.fixed _ s.branch) (.fixed _ s.reverse)
      (.one gt (scanCode s.toFits h)
        (.fixed (.proj (n := 2) 0) (Nat.lt_trans (by decide : 0 < 3) gt))) z0) z0

def checkEq (s : GateFits S) (t : GateFits T) (e : Proof Δ (.eq (S.code p) (T.code q))) :
    Proof Δ (.eq (S.code (TreeScan.checkAt p)) (T.code (TreeScan.checkAt q))) :=
  (Proof.symmEq (checkCode s (p := p) (z := S.code p) (.refl _))).eqTrans (checkCode t e)

def provesEq (σ : Slots n m) (s : GateFits S) (t : GateFits T)
    (e : Proof Δ (.eq (S.code p) (T.code q)))
    (sa : termPeak x < S.arity) (ta : termPeak x < T.arity)
    (sb : termPeak g < S.arity) (tb : termPeak g < T.arity) :
    Proof Δ (.eq (S.form σ (TreeScan.provesAt p x g)) (T.form σ (TreeScan.provesAt q x g))) := by
  have l : Proof Δ (.eq (S.expr (σ 0) (.binary (TreeScan.checkAt p) x g))
      (T.expr (σ 0) (.binary (TreeScan.checkAt q) x g))) := by
    apply app (σ 0) (checkEq s t e)
    intro i
    cases i using Fin.cases with
    | zero => exact unchanged _ _ sa ta
    | succ i =>
      cases i using Fin.cases with
      | zero => exact unchanged _ _ sb tb
      | succ i => exact Fin.elim0 i
  exact pairMove 1 l
    (unchanged (σ 0) .one (Nat.lt_of_lt_of_le (by change 0 < 4; decide : termPeak (.one (n := m)) < 4) s.wide)
      (Nat.lt_of_lt_of_le (by change 0 < 4; decide : termPeak (.one (n := m)) < 4) t.wide))

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.Bridge
