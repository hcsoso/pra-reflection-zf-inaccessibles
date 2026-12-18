import TimeTravelZF.BoundaryCommandDescent
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Selector
open TreeScan.Library (Site Reach advance paths)
open TreeScan.Library.Encode (code val)
open Theory.Compile.TowerReplay (start point atSite rules lookup locate)
variable {α υ depth nums : Nat} {child : Aux.Tree} {Γ : Aux.Ctx} {pc env : Term n}
variable {bs : List Bool} {P E fallback : Program 3}

open Frame (inside fuel mayPin)
variable {pinCode : Program 3}

def payTerm (v x a : Term n) :=
  Term.ternary .ifZero (fuel (decode v).board) (askReset x) a

def payCode : Program 3 := Inputs.Test.term (payTerm (.var 0) (.var 1) (.var 2))

def payEq (v x a : Term n) :
    Proof Δ (.eq (.ternary payCode v x a) (payTerm v x a)) := by
  have eq : (payTerm (.var 0) (.var 1) (.var 2)).subst (triple v x a) = payTerm v x a := by
    simp only [payTerm,fuel,decode,controls,askReset,ticket,fst,snd,pair,
      Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst]
    all_goals rfl
  rw [← eq]
  exact Inputs.Test.termEq (triple v x a) _

def funded (k : Nat) (P E pinCode fallback : Program 3) :=
  ifOne (test k P) (payCode.apply₃ (.proj 1) pinCode (driverAt P E)) fallback

def onHit (path : Reach (start k) bs (witnessSite α υ depth nums child Γ))
    (atPC : Proof Δ (.eq (.ternary P i z g) (code (witnessSite α υ depth nums child Γ))))
    (E pinCode fallback : Program 3) :
    Proof Δ (.eq (.ternary (funded k P E pinCode fallback) i z g)
      (payTerm z (.ternary pinCode i z g) (requestAt (.ternary P i z g) (.ternary E i z g)))) := by
  let xs := triple i z g
  have ask := (binaryComp (Δ := Δ) witnessCode P E xs (.refl _) (.refl _)).eqTrans (witnessEq _ _)
  exact Orient.selectYes (xs := xs) (hit path atPC)
    ((ternaryComp payCode (.proj 1) pinCode (driverAt P E) xs (.equation (.proj 1 xs))
      (.refl _) ask).eqTrans (payEq _ _ _))

def onMiss (absent : Proof Δ (Formula.eq (.ternary (test k P) i z g) .one).neg)
    (E pinCode fallback : Program 3) :
    Proof Δ (.eq (.ternary (funded k P E pinCode fallback) i z g) (.ternary fallback i z g)) :=
  Orient.selectNo (xs := triple i z g) absent (.refl _)

def source (k : Nat) (P E pinCode fallback : Program 3) (g i : Term n) :=
  regs k (funded k P E pinCode fallback) g i

def read (k : Nat) (P E pinCode fallback : Program 3) (g i : Term n) (op : Program 3) :=
  Term.ternary op i (source k P E pinCode fallback g i) g

def frame (k : Nat) (P E pinCode fallback : Program 3) (g i : Term n) :=
  (decode (source k P E pinCode fallback g i)).board

def conditions (k : Nat) (P E pinCode fallback : Program 3) (g i : Term n) (α υ depth : Nat) :=
  let b := frame k P E pinCode fallback g i
  let env := read k P E pinCode fallback g i E
  Formula.conj (.imp (.eq (fuel b) .zero) (mayPin k b (read k P E pinCode fallback g i pinCode)))
    (.imp (nonzeroTerm (fuel b)) (.conj (Internal.lower (size env) (.numeral depth))
      (inside k b (Env.get env (.numeral α)) (Env.get env (.numeral υ)))))

def fundedStep (path : Reach (start k) bs (witnessSite α υ depth nums child Γ))
    (old : Proof Δ (current k (compile k (funded k P E pinCode fallback)) g i))
    (atPC : Proof Δ (.eq (read k P E pinCode fallback g i P)
      (code (witnessSite α υ depth nums child Γ))))
    (ok : Proof Δ (conditions k P E pinCode fallback g i α υ depth)) :
    let driver := funded k P E pinCode fallback
    Proof Δ (.conj (permitted k (compile k driver) g i)
      (current k (compile k driver) g (.unary .succ i))) := by
  let driver := funded k P E pinCode fallback
  let b := frame k P E pinCode fallback g i
  let x := read k P E pinCode fallback g i pinCode
  let pc := read k P E pinCode fallback g i P
  let env := read k P E pinCode fallback g i E
  have action := onHit path atPC E pinCode fallback
  refine Orient.split (.eq (fuel b) .zero) ?_ ?_
  · have none : Proof (Formula.eq (fuel b) .zero :: Δ) (.eq (fuel b) .zero) := assumeEq
    have cmd : Proof (Formula.eq (fuel b) .zero :: Δ) (.eq (inputAt k driver g i) (askReset x)) :=
      (PRA.under _ action).eqTrans ((mapThree .ifZero none (.refl _) (.refl _)).eqTrans (zeroBranch _ _))
    have result := Frame.perform (PRA.under _ old) cmd (.impElim (PRA.under _ (.conjLeft ok)) none)
    exact .conjIntro (.conjLeft result) (.conjLeft (.conjRight result))
  · have live : Proof (nonzeroTerm (fuel b) :: Δ) (nonzeroTerm (fuel b)) := .logical (.premise .zero)
    have cmd : Proof (nonzeroTerm (fuel b) :: Δ) (.eq (inputAt k driver g i) (requestAt pc env)) :=
      (PRA.under _ action).eqTrans (chooseRight live _ _)
    have data := Proof.impElim (PRA.under _ (.conjRight ok)) live
    have slots := bindings path (.conjLeft data)
    have paid := Frame.atDebit (.conjRight data)
    have result := witnessDraw (PRA.under _ old) cmd (PRA.under _ atPC)
      (.conjLeft slots) (.conjRight slots) (Frame.paid live) (.conjLeft paid)
      (.conjLeft (.conjRight paid)) (.conjRight (.conjRight paid))
    have step := Proof.conjLeft result
    exact .conjIntro (.conjLeft step) (.conjLeft (.conjRight step))

end Selector
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
