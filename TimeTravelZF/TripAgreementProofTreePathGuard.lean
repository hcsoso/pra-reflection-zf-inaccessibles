import TimeTravelZF.TripAgreementProofTreePathFold

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Path
open PairRange

/-- Raw indices below the padding need no proof. All others must pass
the test on the recovered path and remaining fuel. -/
def gate : Formula 3 := .imp (.eq (.var 0) (.var 1)) (.eq (.var 2) .one)
theorem gateFree : QuantifierFree gate := .imp (.eq _ _) (.eq _ _)

def fuel (H i : Term n) := Term.binary .sub (snd i) (limit H)
def rebuild (H i : Term n) := addr H (fuel H i) (fst i)
def query (test : Program 2) (H r d p : Term n) :=
  Formula.eq (.binary test (pair p d) (pair H r)) .one

def fields (test : Program 2) : Arguments 2 3 :=
  let i : Program 2 := .proj 0
  let e : Program 2 := .proj 1
  let cap := limitCode.apply₂ (leftCode.apply₁ e) (constNat 2 1)
  let d := Program.sub.apply₂ (rightCode.apply₁ i) cap
  let p := leftCode.apply₁ i
  .cons i (.cons (pairCode.apply₂ p (add.apply₂ cap d))
    (.cons (test.apply₂ (pairCode.apply₂ p d) e) .nil))

def guarded (test : Program 2) : Program 2 := .comp (Test.code gate) (fields test)

def gateEq (test : Program 2) (H r i : Term n) :
    Proof Δ (.eq (.binary (guarded test) i (pair H r)) (.app (Test.code gate)
      (input i (rebuild H i) (.binary test (pair (fst i) (fuel H i)) (pair H r))))) := by
  let ys : Fin 2 → Term n := Fin.cases i (Fin.cases (pair H r) Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have env : Proof Δ (.eq (.app (.proj 1) ys) (pair H r)) := .equation (.proj 1 ys)
  have cap := binaryComp limitCode _ (constNat 2 1) ys
    ((unaryComp .leftCode _ ys env).eqTrans (pairFields.left _ _))
    (unaryComp .succ (.zero 2) ys (.equation (.zero ys)))
  have remain := binaryComp .sub _ _ ys (unaryComp .rightCode _ ys idx) cap
  have path := unaryComp .leftCode _ ys idx
  refine Proof.replaceArgs (f := Test.code gate) (xs := argumentTerms ys (fields test))
    (ys := input i (rebuild H i) (.binary test (pair (fst i) (fuel H i)) (pair H r)))
    (.equation (.comp _ _ ys)) ?_
  exact consEq idx (consEq (binaryComp .pairCode _ _ ys path (binaryComp .add _ _ ys cap remain))
    (consEq (binaryComp test _ _ ys (binaryComp .pairCode _ _ ys path remain) env)
      (fun j => Fin.elim0 j)))

theorem gateSub (i j k : Term n) :
    gate.subst (input i j k) = Formula.imp (.eq i j) (.eq k .one) := by
  simp only [gate,input,Formula.subst,Term.subst,Term.subst_one,Fin.cases_zero]
  rfl

variable {H : Term n} {test : Program 2}
def admit (h : Proof Δ (.imp (.eq i (rebuild H i)) (query test H r (fuel H i) (fst i)))) :
    Proof Δ (Inputs.ok (guarded test) i (pair H r)) := by
  unfold query at h
  rw [← gateSub] at h
  exact (gateEq _ _ _ _).eqTrans ((Test.correct _ gateFree).give h)

def obtainAt (h : Proof Δ (Inputs.ok (guarded test) (addr H d p) (pair H r))) :
    Proof Δ (query test H r d p) := by
  have e := (Test.correct _ gateFree).take ((gateEq _ _ _ _).symmEq.eqTrans h)
  rw [gateSub] at e
  have l := pairFields.left (Γ := Δ) p (radius H d)
  have f := (mapTwo .sub (pairFields.right (Γ := Δ) p (radius H d)) (.refl (limit H))).eqTrans
    (cancelFirst _ _)
  have base := mapTwo .pairCode l (mapTwo .add (.refl (limit H)) f)
  exact (mapTwo test (mapTwo .pairCode l f).symmEq (.refl _)).eqTrans (.impElim e base.symmEq)
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
