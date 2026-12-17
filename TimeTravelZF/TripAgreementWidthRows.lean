import TimeTravelZF.TripAgreementWidthProject

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

namespace Compiler

/-- Keep the pre-existing normalized scanner in the first component.
The second component certifies exactly the address the machine visits. -/
def widthRow : Program 3 :=
  let x := lowerCode.apply₁ (.proj 1 : Program 3)
  let d := leftCode.apply₁ (rightCode.apply₁ (.proj 0 : Program 3))
  (course (step rule)).apply₁ (pairCode.apply₂ x (add.apply₂ x (add.apply₂ x d)))

def basic := normalized Replace.scanner
def test := Internal.gate basic (constNat 3 1) widthRow

def project : Projection.Implies test basic := by
  intro m Γ x a b h
  exact .conjLeft (gateElim (a := basic) (c := widthRow) (xs := input x a b)
    (.refl _) (numeralEquation _ 1) h)

def testAt (p d g a b : Term n) :
    Tests Δ (input (frame p d g) a b) test
      (.conj (.eq (.ternary basic (frame p d g) a b) .one) (valid (lowered a) d)) := by
  let ys := input (frame p d g) a b
  have base := currentEq (Δ := Δ) (frame p d g) a b
  have raw : Proof Δ (.eq (.app (.proj 1) ys) a) := .equation (.proj 1 ys)
  have X := unaryComp lowerCode _ ys raw
  have D := (unaryComp .leftCode _ ys ((unaryComp .rightCode _ ys base).eqTrans
    (pairFields.right _ _))).eqTrans (pairFields.left _ _)
  exact guardTest (.refl _) (numeralEquation ys 1)
    (finalTest (unaryComp _ _ ys (binaryComp .pairCode _ _ ys X
      (binaryComp .add _ _ ys X (binaryComp .add _ _ ys X D)))))

def read {a b : Term n} (scope : Proof Δ (inScope d g))
    (h : Proof Δ (.eq (.ternary (guarded test) (frame p d g) a b) .one)) :
    Proof Δ (valid (lowered a) d) :=
  .conjRight ((testAt p d g a b).elim (guardElim test scope h))

def Row (j : Nat) :=
  ∀ {m : Nat} {Γ : List (Formula m)} (p d g t a b : Term m),
    let x := atFrame (.numeral j) p d g
    let s := Term.binary (checkerBranches j) x t
    Proof Γ (inScope d g) → Proof Γ (nonzeroTerm s) → Proof Γ (inputOK test s a b) →
    Proof Γ (valid (lowered (addressFormula j p g (hd a) (hd (tl a)))) d)

def constructorAt {j : Nat} (lt : j < 11) (width : Row j) :
    Constructor j (.zero 3) test where
  derive := by
    intro m Γ p d g t a b x s scope live ok
    have base := (Replace.everyRow j lt).derive p d g t a b scope live
      (Projection.inputs project live ok)
    exact (testAt _ _ _ _ _).intro (.conjIntro base (width p d g t a b scope live ok))

def refutation (rows : ∀ j, j < 11 → Row j) (p : Term n)
    (ok : Proof Δ (.eq (.unary refuteZF p) .one)) :
    Proof Δ (valid (.unary (Source.compileWith Source.sourceBuilder) p) .zero) := by
  let f := ZF.ScriptStack.compiler Source.sourceBuilder
  have h := rootCertificate (make := fun _ => .zero 3)
    (fun j lt => constructorAt lt (rows j lt)) p ok
  have out := Proof.conjRight ((testAt p .zero .zero _ _).elim h)
  let xs : Fin 1 → Term n := Fin.cases p Fin.elim0
  have e := unaryComp (Δ := Δ) lowerCode f xs (.refl _)
  exact change e.symmEq (.refl _) out

def conclusion (rows : ∀ j, j < 11 → Row j) (p a : Term n)
    (ok : Proof Δ (.eq (.binary checkZF p a) .one)) : Proof Δ (valid (conclusionAddress p a) .zero) := by
  have h := conclusionRow (allConstructors (make := fun _ => .zero 3)
    (fun j lt => constructorAt lt (rows j lt))) p a ok
  exact .conjRight ((testAt p .zero (Script.denied a) _ _).elim h)

end Compiler
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
