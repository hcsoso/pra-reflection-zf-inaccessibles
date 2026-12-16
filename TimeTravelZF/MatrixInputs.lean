import TimeTravelZF.FiniteKeep

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Compare
open Script.Scan Lowering Single ZF.Bisimulation

variable {q : Program 3} {x y a b g d l r : Term n}

def same (x y : Term n) := rendered (joinCode 0 x y)
def triple (x y a b : Term n) :=
  push (same x y) (push (rendered a) (Single.one (tagTerm 8 (rendered b))))
def inst (a x : Term n) := Term.binary formulaInstantiate a x
def output (x y a b : Term n) := Term.binary Source.Matrix.matrixP
  (.binary .pairCode a b) (.binary .pairCode x y)
def certified (q : Program 3) (x y a b : Term n) := rawAt q (output x y a b) (triple x y a b)

def includeThree (eq : Proof Δ (present g (same x y))) (pos : Proof Δ (present g (rendered a)))
    (neg : Proof Δ (present g (tagTerm 8 (rendered b)))) :
    Proof Δ (Keep.included g 3 (triple x y a b)) :=
  Keep.cons eq (Keep.cons pos (Keep.cons neg (m := 0) (.refl _)))

def bounds (h : Proof Δ (fitsAt d (joinCode 0 x y))) :
    Proof Δ (.conj (Internal.lower d (.unary .succ x)) (Internal.lower d (.unary .succ y))) := by
  have e := atomArity (Δ := Δ) 0 (by decide) x y
  have le := Inst.strip (slotBound (d := d) (x := atomWidth x y) (liveEq (scopeOpen d _ _ e) h))
  have m := maxBounds (Δ := Δ) x y
  exact .conjIntro (extendBound le (incBound (.conjLeft m))) (extendBound le (incBound (.conjRight m)))

structure Inputs (Δ : List (Formula n)) (d g x y a : Term n) where
  body : Proof Δ (fitsAt (.unary .succ d) a)
  left : Proof Δ (Internal.lower d (.unary .succ x))
  right : Proof Δ (Internal.lower d (.unary .succ y))
  sub : Proof Δ (Keep.included (translated g) 3 (triple x y (inst a x) (inst a y)))

def pass {x y : Term n} (h : Proof Δ (nonzeroTerm (oneGuard x y))) :
    Proof Δ (nonzeroTerm y) := liveEq (.conjRight (guardFacts h)) h

def inputs (k p d g t : Term n) (sc : Proof Δ (inScope d g))
    (live : Proof Δ (nonzeroTerm (.binary (checkerBranches 2) (atFrame k p d g) t))) :
    Inputs Δ d g (firstParam p) (leftScript p) (rightScript p) := by
  let xs : Fin 2 → Term n := Fin.cases (atFrame k p d g) (Fin.cases t Fin.elim0)
  have x : Proof Δ (.eq (.app (.proj 0) xs) (atFrame k p d g)) := .equation (.proj 0 xs)
  have tail : Proof Δ (.eq (.app (.proj 1) xs) t) := .equation (.proj 1 xs)
  have a : Proof Δ (.eq (.app Source.headP xs) (firstParam p)) := headParam _ _ _ _ _
  have param : Proof Δ (.eq (.app Source.param xs) p) := paramEq _ _ _ _ _
  have c : Proof Δ (.eq (.app Source.gammaP xs) g) := gammaEq _ _ _ _ _
  have fields := (unaryComp .rightCode _ xs x).eqTrans (pairFields.right _ _)
  have depth := (unaryComp .leftCode _ xs fields).eqTrans (pairFields.left _ _)
  have scripts := unaryComp .rightCode _ xs param
  have b := unaryComp .leftCode _ xs scripts
  have body := unaryComp .rightCode _ xs scripts
  have e := binaryComp .contextMember _ _ xs c (fixedEq 0 (binaryComp .pairCode _ _ xs a b))
  have pos := binaryComp .contextMember _ _ xs c (binaryComp formulaInstantiate _ _ xs body a)
  have neg := binaryComp .contextMember _ _ xs c (fixedEq 2 (binaryComp formulaInstantiate _ _ xs body b))
  have valid := binaryComp scopedZF _ _ xs (unaryComp .succ _ xs depth) body
  have checks := guardValue valid (guardValue e (guardValue pos (guardValue neg (unaryComp .succ _ xs tail))))
  have eq := ternaryComp .ifZero _ (.zero 2) _ xs (unaryComp ArityProgram.setArity _ xs body)
    (.equation (.zero xs)) checks
  have h := liveEq eq live
  have v := liveEq (passLive (needLive h)) h
  have sameMem := Proof.conjLeft (guardFacts (pass v))
  have leftMem := Proof.conjLeft (guardFacts (pass (pass v)))
  have rightMem := Proof.conjLeft (guardFacts (pass (pass (pass v))))
  have bound := bounds (d := d) (x := firstParam p) (y := leftScript p) (memberScope sc sameMem)
  exact ⟨liveEq (Proof.conjLeft (guardFacts v)).symmEq (.succNotZero .zero),
    .conjLeft bound,.conjRight bound,includeThree (translateMember sameMem) (translateMember leftMem)
      (memTransport (.refl _) (renderNeg _).symmEq (translateMember rightMem))⟩

end TreeScan.Compare
end TimeTravelZF.Aux.Replay.Numeric.Internal
