import TimeTravelZF.CounterSegment
import TimeTravelZF.BinderFrames
import TimeTravelZF.DoubleFrames
import TimeTravelZF.UnpackFrames
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

variable {b g q r u v : Term n}

def wrapBudget (k : Term n) (h : Proof Δ (Internal.lower p t)) :
    Proof Δ (Internal.lower (push k p) (.unary .succ t)) :=
  replaceBound (nodeEq _ _).symmEq (.refl _) (incBound (extendBound (rightBudget k p) h))

def unaryStep (step : Proof Δ (.eq (.unary (scriptStep rules) (.unary .succ (stack p d g b)))
      (.unary .succ (stack q x y b))))
    (bound : Proof Δ (Internal.lower p (.unary .succ t)))
    (sub : Proof Δ (segment q x y b t)) :
    Proof Δ (segment p d g b (.unary .succ t)) :=
  .conjIntro bound ((runFirst rules _ _).eqTrans
    ((mapTwo (scriptRun rules) (.refl _) step).eqTrans (.conjRight sub)))

def fresh (sub : Proof Δ (segment p (.unary .succ d) (lifted g) b t)) :
    Proof Δ (segment (push (.numeral 4) p) d g b (.unary .succ t)) :=
  unaryStep ((startRule (j := 4) (by decide) p d g b).eqTrans (freshFacts _ _ _ _ _))
    (wrapBudget _ (.conjLeft sub)) sub

def witnessStep (q b : Term n) (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g (existsCode x))) :
    Proof Δ (.eq (.unary (scriptStep rules)
      (.unary .succ (stack (push (.numeral 7) (.binary .pairCode x q)) d g b)))
      (.unary .succ (stack q (.unary .succ d) (push x (lifted g)) b))) := by
  let k : Term n := .numeral 7
  let p : Term n := (.binary .pairCode x q)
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
  have l := frameBuild ((unaryComp .rightCode _ xs param).eqTrans (pairFields.right _ _)) (unaryComp .succ _ xs depth)
    (binaryComp .nodeCode _ _ xs a (unaryComp (contextMap formulaLift) _ xs c))
  have stack := unaryComp .succ _ xs (binaryComp .nodeCode _ _ xs l tail)
  have gated := guardValue (binaryComp .contextMember _ _ xs c (fixedEq 4 a)) stack
  have eq := ternaryComp .ifZero _ (.zero 2) _ xs (unaryComp ArityProgram.setArity _ xs a)
    (.equation (.zero xs)) gated
  have first := startRule (Δ := Δ) (j := 7) (by decide) p d g t
  have ar := Proof.conjLeft (scopePass (existsScope (memberScope scope mem)))
  exact first.eqTrans (eq.eqTrans ((passLive ar).eqTrans (guardPass _ mem)))

def witness (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g (existsCode x)))
    (sub : Proof Δ (segment q (.unary .succ d) (push x (lifted g)) b t)) :
    Proof Δ (segment (push (.numeral 7) (.binary .pairCode x q)) d g b (.unary .succ t)) :=
  unaryStep (witnessStep q b scope mem)
    (wrapBudget _ (extendBound (rightBudget _ _) (.conjLeft sub))) sub

def doubleStep (q b : Term n) (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g (negCode (negCode x)))) :
    Proof Δ (.eq (.unary (scriptStep rules)
      (.unary .succ (stack (push (.numeral 9) (.binary .pairCode x q)) d g b)))
      (.unary .succ (stack q d (push x g) b))) := by
  let k : Term n := .numeral 9
  let p : Term n := (.binary .pairCode x q)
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
  have l := frameBuild ((unaryComp .rightCode _ xs param).eqTrans (pairFields.right _ _)) depth (binaryComp .nodeCode _ _ xs a c)
  have stack := unaryComp .succ _ xs (binaryComp .nodeCode _ _ xs l tail)
  have gated := guardValue (binaryComp .contextMember _ _ xs c (fixedEq 2 (fixedEq 2 a))) stack
  have eq := ternaryComp .ifZero _ (.zero 2) _ xs (unaryComp ArityProgram.setArity _ xs a)
    (.equation (.zero xs)) gated
  have first := startRule (Δ := Δ) (j := 9) (by decide) p d g t
  have ar := Proof.conjLeft (scopePass (liveEq (negScope d x) (liveEq (negScope _ _) (memberScope scope mem))))
  exact first.eqTrans (eq.eqTrans ((passLive ar).eqTrans (guardPass _ mem)))

def double (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g (negCode (negCode x))))
    (sub : Proof Δ (segment q d (push x g) b t)) :
    Proof Δ (segment (push (.numeral 9) (.binary .pairCode x q)) d g b (.unary .succ t)) :=
  unaryStep (doubleStep q b scope mem)
    (wrapBudget _ (extendBound (rightBudget _ _) (.conjLeft sub))) sub

def unpackStep (q b : Term n) (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g (sourceJoin x y))) :
    Proof Δ (.eq (.unary (scriptStep rules)
      (.unary .succ (stack (push (.numeral 5) (args x y q)) d g b)))
      (.unary .succ (stack q d (push x (push y g)) b))) := by
  let k : Term n := .numeral 5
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
  have l := frameBuild ((unaryComp .rightCode _ xs scripts).eqTrans (pairFields.right _ _)) depth
    (binaryComp .nodeCode _ _ xs a (binaryComp .nodeCode _ _ xs b c))
  have stack := unaryComp .succ _ xs (binaryComp .nodeCode _ _ xs l tail)
  have joined := fixedEq 3 (binaryComp .pairCode _ _ xs a b)
  have gated := guardValue (binaryComp .contextMember _ _ xs c joined) stack
  have test := ternaryComp .ifZero _ (.zero 2) _ xs (unaryComp ArityProgram.setArity _ xs b)
    (.equation (.zero xs)) gated
  have eq := ternaryComp .ifZero _ (.zero 2) _ xs (unaryComp ArityProgram.setArity _ xs a)
    (.equation (.zero xs)) test
  have first := startRule (Δ := Δ) (j := 5) (by decide) p d g t
  have parts := joinScope (memberScope scope mem)
  have ar := Proof.conjLeft (scopePass (Proof.conjLeft parts))
  have br := Proof.conjLeft (scopePass (Proof.conjRight parts))
  exact first.eqTrans (eq.eqTrans ((passLive ar).eqTrans ((passLive br).eqTrans (guardPass _ mem))))

def unpack (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g (sourceJoin x y)))
    (sub : Proof Δ (segment q d (push x (push y g)) b t)) :
    Proof Δ (segment (push (.numeral 5) (args x y q)) d g b (.unary .succ t)) :=
  unaryStep (unpackStep q b scope mem)
    (wrapBudget _ (extendBound (rightBudget _ _) (extendBound (rightBudget _ _) (.conjLeft sub)))) sub

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
