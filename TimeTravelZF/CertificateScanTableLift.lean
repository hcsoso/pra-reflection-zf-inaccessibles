import TimeTravelZF.CertificateScanTableClassify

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

namespace Lift
variable {u v : Term n}

def rises (x y : Term n) := Formula.imp (.eq x .one) (.eq y .one)

def accepts (space : Space slot) (a : Program 3)
    (yes : Procedure slot Δ (TreeScan.accepted q x)) :
    Procedure slot Δ (TreeScan.accepted (overlay q a) x) := by
  have gt := space.wide
  have nz : Procedure slot Δ (nonzeroTerm x) := by
    refine .impElim (.small gt ?_) yes
    refine .impIntro (.impIntro (.impElim ⟨.succNotZero .zero,fun _ _ => trivial⟩ ?_))
    exact .eqTrans (ArithmeticRow.symmEq (.logical (.premise (.succ .zero))))
      (.eqTrans (.unary (TreeScan.scan q) (.logical (.premise .zero)))
        (Dynamic.Session.UnaryRead.scanZero q))
  have u := Procedure.chainEq gt (.small gt (legacyRow q (overlay q a) x)) yes
  exact .chainEq gt (openScan space (overlay q a) x nz)
    (.chainEq gt (.small gt (branch (legacy q) a (overlay q a) x))
      ((switchAt gt _ _).conjLeft.impElim u))

def transfer (space : Space slot) (q a b : Program 3) (x : Term n) :
    Procedure slot Δ (rises (.unary (TreeScan.scan q) x)
      (.unary (TreeScan.scan (overlay (overlay q a) b)) x)) :=
  .impIntro (accepts space b (accepts space a (.logical (.premise .zero))))

def monotone (p : Program 3) (x y z u v : Term n) :=
  Formula.imp (rises y u) (.imp (rises z v)
    (.imp (.eq (.ternary p x y z) .one) (.eq (.ternary p x u v) .one)))

def unary (tag : Nat) (c d : Program 2) (x y z u v : Term n) :
    Proof [] (monotone (unaryRule tag c d) x y z u v) := by
  let p := unaryRule tag c d
  let Γ := [Formula.eq (.ternary p x y z) .one, rises z v, rises y u]
  have old : Proof Γ (.eq (.ternary p x y z) .one) := assumeEq
  have info := (unaryTest tag c d x _ _ _ y z _ _ (.refl _) (.refl _) (.refl _)
    (.refl _) (.refl _)).elim old
  have t := Proof.conjRight info
  have r := Proof.conjRight t
  have left := Proof.impElim (show Proof Γ (rises y u) from
    .logical (.premise (.succ (.succ .zero)))) (.conjRight r)
  exact .impIntro (.impIntro (.impIntro ((unaryTest tag c d x _ _ _ u v _ _
    (.refl _) (.refl _) (.refl _) (.refl _) (.refl _)).intro
    (.conjIntro (.conjLeft info) (.conjIntro (.conjLeft t) (.conjIntro (.conjLeft r) left))))))

def cut (x y z u v : Term n) : Proof [] (monotone cutRule x y z u v) := by
  let Γ := [Formula.eq (.ternary cutRule x y z) .one, rises z v, rises y u]
  have old : Proof Γ (.eq (.ternary cutRule x y z) .one) := assumeEq
  have info := (cutTest x _ _ _ _ y z (.refl _) (.refl _) (.refl _) (.refl _)).elim old
  have t := Proof.conjRight info
  have r := Proof.conjRight t
  have h := Proof.conjRight r
  exact .impIntro (.impIntro (.impIntro ((cutTest x _ _ _ _ u v
    (.refl _) (.refl _) (.refl _) (.refl _)).intro
    (.conjIntro (.conjLeft info) (.conjIntro (.conjLeft t) (.conjIntro (.conjLeft r)
      (.conjIntro (.impElim (.logical (.premise (.succ (.succ .zero)))) (.conjLeft h))
        (.impElim (.logical (.premise (.succ .zero))) (.conjRight h)))))))))

def keep (m : Nat) (x y z u v : Term n) :
    Proof [] (monotone (TreeScan.Keep.rule m) x y z u v) := by
  let Γ := [Formula.eq (.ternary (TreeScan.Keep.rule m) x y z) .one, rises z v, rises y u]
  have old : Proof Γ (.eq (.ternary (TreeScan.Keep.rule m) x y z) .one) := assumeEq
  have info := (TreeScan.Keep.test m x _ _ _ y z (.refl _) (.refl _) (.refl _)).elim old
  have t := Proof.conjRight info
  have r := Proof.conjRight t
  exact .impIntro (.impIntro (.impIntro ((TreeScan.Keep.test m x _ _ _ u v
    (.refl _) (.refl _) (.refl _)).intro
    (.conjIntro (.conjLeft info) (.conjIntro (.conjLeft t)
      (.conjIntro (.impElim (.logical (.premise (.succ (.succ .zero)))) (.conjLeft r))
        (.conjRight r)))))))

end Lift

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
