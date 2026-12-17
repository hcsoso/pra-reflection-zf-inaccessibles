import TimeTravelZF.CounterParameters
import TimeTravelZF.SplitFrames
import TimeTravelZF.InstFrames
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

variable {b g q r u v : Term n}

def strip (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g (negCode x))) :
    Proof Δ (fitsAt d x) :=
  liveEq (negScope d _) (memberScope scope mem)

def instCode (x y q : Term n) := push (.numeral 8) (args x y q)
def instanceOf (x y : Term n) := negCode (.binary formulaInstantiate x y)

def instStep (q b : Term n) (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g (negCode (existsCode x))))
    (fit : Proof Δ (Internal.lower d (.unary .succ y))) :
    Proof Δ (.eq (.unary (scriptStep rules)
      (.unary .succ (stack (push (.numeral 8) (args x y q)) d g b)))
      (.unary .succ (stack q d (push (instanceOf x y) g) b))) := by
  let k : Term n := .numeral 8
  let p : Term n := (args x y q)
  let t := b
  let xs : Fin 2 → Term n := Fin.cases (atFrame k p d g) (Fin.cases t Fin.elim0)
  have fr : Proof Δ (.eq (.app (.proj 0) xs) (atFrame k p d g)) := .equation (.proj 0 xs)
  have tail : Proof Δ (.eq (.app (.proj 1) xs) t) := .equation (.proj 1 xs)
  have a : Proof Δ (.eq (.app Source.headP xs) x) :=
    (headParam _ _ _ _ _).eqTrans (pairFields.left _ _)
  have param : Proof Δ (.eq (.app Source.param xs) p) := paramEq _ _ _ _ _
  have c : Proof Δ (.eq (.app Source.gammaP xs) g) := gammaEq _ _ _ _ _
  have fields := (unaryComp .rightCode _ xs fr).eqTrans (pairFields.right _ _)
  have depth := (unaryComp .leftCode _ xs fields).eqTrans (pairFields.left _ _)
  have scripts := (unaryComp .rightCode _ xs param).eqTrans (pairFields.right _ _)
  have b := (unaryComp .leftCode _ xs scripts).eqTrans (pairFields.left _ _)
  have neg := fixedEq 2 (binaryComp formulaInstantiate _ _ xs a b)
  have l := frameBuild ((unaryComp .rightCode _ xs scripts).eqTrans (pairFields.right _ _)) depth
    (binaryComp .nodeCode _ _ xs neg c)
  have stack := unaryComp .succ _ xs (binaryComp .nodeCode _ _ xs l tail)
  have joined := fixedEq 2 (fixedEq 4 a)
  have gated := guardValue (binaryComp .contextMember _ _ xs c joined) stack
  have test := ternaryComp .ifZero _ (.zero 2) _ xs (binaryComp .sub _ _ xs depth b)
    (.equation (.zero xs)) gated
  have eq := ternaryComp .ifZero _ (.zero 2) _ xs (unaryComp ArityProgram.setArity _ xs a)
    (.equation (.zero xs)) test
  have first := startRule (Δ := Δ) (j := 8) (by decide) p d g t
  have ar := Proof.conjLeft (scopePass (existsScope (strip scope mem)))
  have br := diffLive fit
  exact first.eqTrans (eq.eqTrans ((passLive ar).eqTrans ((passLive br).eqTrans (guardPass _ mem))))

def inst (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g (negCode (existsCode x))))
    (fit : Proof Δ (Internal.lower d (.unary .succ y)))
    (sub : Proof Δ (segment q d (push (instanceOf x y) g) b t)) :
    Proof Δ (segment (push (.numeral 8) (args x y q)) d g b (.unary .succ t)) :=
  unaryStep (instStep q b scope mem fit)
    (wrapBudget _ (extendBound (rightBudget _ _) (extendBound (rightBudget _ _) (.conjLeft sub)))) sub

def splitCode (x y l r : Term n) := push (.numeral 6) (args x y (.binary .pairCode l r))

def splitStep (left right b : Term n) (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g (negCode (sourceJoin x y)))) :
    Proof Δ (.eq (.unary (scriptStep rules)
      (.unary .succ (stack (push (.numeral 6) (args x y (.binary .pairCode left right))) d g b)))
      (.unary .succ (stack left d (push (negCode x) g) (stack right d (push (negCode y) g) b)))) := by
  let k : Term n := .numeral 6
  let p : Term n := (args x y (.binary .pairCode left right))
  let t := b
  let xs : Fin 2 → Term n := Fin.cases (atFrame k p d g) (Fin.cases t Fin.elim0)
  have fr : Proof Δ (.eq (.app (.proj 0) xs) (atFrame k p d g)) := .equation (.proj 0 xs)
  have tail : Proof Δ (.eq (.app (.proj 1) xs) t) := .equation (.proj 1 xs)
  have a : Proof Δ (.eq (.app Source.headP xs) x) :=
    (headParam _ _ _ _ _).eqTrans (pairFields.left _ _)
  have param : Proof Δ (.eq (.app Source.param xs) p) := paramEq _ _ _ _ _
  have c : Proof Δ (.eq (.app Source.gammaP xs) g) := gammaEq _ _ _ _ _
  have fields := (unaryComp .rightCode _ xs fr).eqTrans (pairFields.right _ _)
  have depth := (unaryComp .leftCode _ xs fields).eqTrans (pairFields.left _ _)
  have scripts := (unaryComp .rightCode _ xs param).eqTrans (pairFields.right _ _)
  have b := (unaryComp .leftCode _ xs scripts).eqTrans (pairFields.left _ _)
  have pair := (unaryComp .rightCode _ xs scripts).eqTrans (pairFields.right _ _)
  have l := frameBuild ((unaryComp .leftCode _ xs pair).eqTrans (pairFields.left _ _)) depth
    (binaryComp .nodeCode _ _ xs (fixedEq 2 a) c)
  have r := frameBuild ((unaryComp .rightCode _ xs pair).eqTrans (pairFields.right _ _)) depth
    (binaryComp .nodeCode _ _ xs (fixedEq 2 b) c)
  have stack := unaryComp .succ _ xs
    (binaryComp .nodeCode _ _ xs l (binaryComp .nodeCode _ _ xs r tail))
  have joined := fixedEq 3 (binaryComp .pairCode _ _ xs a b)
  have gated := guardValue (binaryComp .contextMember _ _ xs c (fixedEq 2 joined)) stack
  have test := ternaryComp .ifZero _ (.zero 2) _ xs (unaryComp ArityProgram.setArity _ xs b)
    (.equation (.zero xs)) gated
  have eq := ternaryComp .ifZero _ (.zero 2) _ xs (unaryComp ArityProgram.setArity _ xs a)
    (.equation (.zero xs)) test
  have first := startRule (Δ := Δ) (j := 6) (by decide) p d g t
  have parts := joinScope (strip scope mem)
  have ar := Proof.conjLeft (scopePass (Proof.conjLeft parts))
  have br := Proof.conjLeft (scopePass (Proof.conjRight parts))
  exact first.eqTrans (eq.eqTrans ((passLive ar).eqTrans ((passLive br).eqTrans (guardPass _ mem))))

def splitNeg (scope : Proof Δ (inScope d g))
    (mem : Proof Δ (present g (negCode (sourceJoin x y))))
    (left : Proof Δ (segment l d (push (negCode x) g) (stack r d (push (negCode y) g) b) u))
    (right : Proof Δ (segment r d (push (negCode y) g) b v)) :
    Proof Δ (segment (splitCode x y l r) d g b (.unary .succ (.binary .add u v))) := by
  have h := addBudget u (Proof.conjLeft right)
  have rev := replaceBound (addComm _ _) (addComm _ _) h
  have sum := extendBound (pairBudget l r) (extendBound (addBudget r (.conjLeft left)) rev)
  exact fork (splitStep l r b scope mem)
    (wrapBudget _ (extendBound (rightBudget _ _) (extendBound (rightBudget _ _) sum))) left right

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
