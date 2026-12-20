import TimeTravelZF.CertificatePathCode

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.PathCode
open Program Stopping Coding PRLogic
open Aux Aux.Replay Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Lowering
open Inaccessible.Induction.Transfer
open TreeScan.Library (paths follow stepP)

open Pattern (eval consEval numeralEval)
open Scan (cons)
open TreeScan.Travel.Inputs
open GateCode (app threeArgs threeArgsEq)
variable {n m : Nat} {ρ : Fin n → Nat} {x y z : Term n} {a b c : Program m}

def unary (f x : Term n) := app 1 f (cons x (.numeral 0))
def binary (f x y : Term n) := app 2 f (cons x (cons y (.numeral 0)))
def branch (x y z : Term n) := threeArgs (.numeral (program ifZero)) x y z

theorem unaryEq {f : Program 1} (hf : eval ρ y = program f) (hx : eval ρ x = program a) :
    eval ρ (unary y x) = program (f.apply₁ a) := by
  simp only [unary,app,consEval,numeralEval,hf,hx,apply₁,program,args]
theorem binaryEq {f : Program 2} (hf : eval ρ z = program f) (hx : eval ρ x = program a)
    (hy : eval ρ y = program b) : eval ρ (binary z x y) = program (f.apply₂ a b) := by
  simp only [binary,app,consEval,numeralEval,hf,hx,hy,apply₂,program,args]

theorem branchEq (hx : eval ρ x = program a) (hy : eval ρ y = program b)
    (hz : eval ρ z = program c) : eval ρ (branch x y z) = program (ifZero.apply₃ a b c) :=
  threeArgsEq (numeralEval _ _) hx hy hz

def guard (m : Nat) (x y z : Term n) :=
  let f := Term.numeral (n := n) (program sub)
  branch (binary f x y) (branch (binary f y x) z (.numeral (program (.zero m))))
    (.numeral (program (.zero m)))

theorem guardEq (hx : eval ρ x = program a) (hy : eval ρ y = program b)
    (hz : eval ρ z = program c) :
    eval ρ (guard m x y z) = program (Internal.gate a b c) :=
  branchEq (binaryEq (numeralEval _ _) hx hy)
    (branchEq (binaryEq (numeralEval _ _) hy hx) hz (numeralEval _ _)) (numeralEval _ _)

def either (m : Nat) (x y : Term n) :=
  let v := Term.numeral (n := n) (program (constNat m 1))
  branch (guard m x v v) y v

theorem eitherEq (hx : eval ρ x = program a) (hy : eval ρ y = program b) :
    eval ρ (either m x y) = program (TreeScan.eitherP a b) :=
  branchEq (guardEq hx (numeralEval _ _) (numeralEval _ _)) hy (numeralEval _ _)

def start (x : Term n) :=
  let v := Term.numeral (n := n) (program (.zero 3))
  unary (.numeral (program lowerCode)) (binary x v v)

theorem startEq {f : Program 2} (hx : eval ρ x = program f) :
    eval ρ (start x) = program (lowerCode.apply₁ (TreeScan.ClosedUse.constant f)) :=
  unaryEq (numeralEval _ _) (binaryEq hx (numeralEval _ _) (numeralEval _ _))

def turn (b x : Term n) :=
  unary (Traversal.choose b (.numeral (program leftCode)) (.numeral (program rightCode)))
    (unary (.numeral (program rightCode)) (unary (.numeral (program pred)) x))

theorem turnEq {p : Program 3} {d : Bool} (h : eval ρ y = d.toNat) (hx : eval ρ x = program p) :
    eval ρ (turn y x) = program (stepP d p) := by
  unfold turn
  apply unaryEq _ (unaryEq (numeralEval _ _) (unaryEq (numeralEval _ _) hx))
  rw [Traversal.select,h]
  cases d
  · rw [ite_eq_left (show false.toNat = 0 from rfl)]
    exact numeralEval _ _
  · rw [ite_eq_right (show true.toNat ≠ 0 by decide)]
    exact numeralEval _ _

end TimeTravelZF.Arithmetic.Certificate.PathCode