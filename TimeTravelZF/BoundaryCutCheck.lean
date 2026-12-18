import TimeTravelZF.BoundaryCutPrograms
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Theory.Compile
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script Script.Scan TreeScan
open TreeScan.Travel.Agreement Lowering
variable {n : Nat} {Δ : List (Formula n)} {p a g t b x y l r : Term n}

def checkRefutationCut (k : Nat) (ok : Proof Δ (.eq (.unary (refute (k+1)) p) .one)) :
    Proof Δ (checked k (.unary (refutationCut k) p) (base k)) := by
  let xs : Fin 1 → Term n := Fin.cases p Fin.elim0
  have A : Proof Δ (.eq (.app (assP 1 k) xs) (asserted k)) := constPAt _ xs
  have G := baseAt (Δ := Δ) k xs
  have U := binaryComp .nodeCode _ _ xs A (Proof.equation (.zero xs))
  have L : Proof Δ (.eq (.app (refutation (k+1)) xs) (.unary (refutation (k+1)) p)) := .refl _
  exact joinAt G (keepAt U (binaryComp .nodeCode _ _ xs A G) L) (rightAt k xs)
    (includeOne (presentHead _ _) (preserve k (singletonTree k ok))) (bookValid k)

/-- The old denial stays in the conclusion. The left child exchanges
the two old formulas and the right child ignores the denial. -/
def checkProofCut (k : Nat) (ok : Proof Δ (.eq (.binary (check (k+1)) p a) .one)) :
    Proof Δ (checked k (.binary (proofCut k) p a) (deniedCtx (rendered a) (base k))) := by
  let xs : Fin 2 → Term n := Fin.cases p (Fin.cases a Fin.elim0)
  have A : Proof Δ (.eq (.app (assP 2 k) xs) (asserted k)) := constPAt _ xs
  have H := baseAt (Δ := Δ) k xs
  have arg : Proof Δ (.eq (.app (.proj 1) xs) a) := .equation (.proj 1 xs)
  have D := fixedEq 8 (unaryComp (Source.render ZF.Bisimulation.templates) _ xs arg)
  have G := binaryComp .nodeCode _ _ xs D H
  have U := binaryComp .nodeCode _ _ xs D (binaryComp .nodeCode _ _ xs A (.equation (.zero xs)))
  have V := binaryComp .nodeCode _ _ xs (fixedEq 8 A) H
  have L : Proof Δ (.eq (.app (proofTree (k+1)) xs) (.binary (proofTree (k+1)) p a)) := .refl _
  exact joinAt G (keepAt U (binaryComp .nodeCode _ _ xs A G) L)
    (keepAt V (binaryComp .nodeCode _ _ xs (fixedEq 8 A) G) (rightAt k xs))
    (includeTwo (presentTail _ (presentHead _ _)) (presentHead _ _) (preserve k (pairTree k ok)))
    (includeTwo (presentHead _ _) (presentTail _ (presentTail _ (presentHead _ _))) (bookValid k))

def refutationsInPRA (k : Nat) : Proof (n := 0) [] (.all (.imp
    (.eq (.unary (refute (k+1)) (.var 0)) .one)
    (checked k (.unary (refutationCut k) (.var 0)) (base k)))) :=
  .allIntro (.impIntro (checkRefutationCut k assumeEq))

def proofsInPRA (k : Nat) : Proof (n := 0) [] (.all (.all (.imp
    (.eq (.binary (check (k+1)) (.var 1) (.var 0)) .one)
    (checked k (.binary (proofCut k) (.var 1) (.var 0))
      (deniedCtx (rendered (.var 0)) (base k)))))) :=
  .allIntro (.allIntro (.impIntro (checkProofCut k assumeEq)))
end TimeTravelZF.Inaccessible.Theory.Compile
