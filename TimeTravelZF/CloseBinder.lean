import TimeTravelZF.SingleKeep

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Close
open Script.Scan Lowering Single ZF.Bisimulation
open Source.Schema (single wrap addBinder universal advance repeatP)
open Source.Matrix (cons flipP witnessP)
open Source.Clause (renderP)

variable {q : Program 3} {a i k d g l x y : Term n}

structure Paths (q : Program 3) where
  keep : Includes Single.rule q
  witness : Includes witnessRule q
  cuts : Includes cutRule q
  clashes : Includes clashRule q

def allCode (a : Term n) := negCode (existsCode (negCode a))
def goalCtx (a : Term n) := Single.one (rendered (negCode a))

def rawMove (e : Proof Δ (.eq x y)) (f : Proof Δ (.eq g a)) (h : Proof Δ (rawAt q y a)) :
    Proof Δ (rawAt q x g) := transport (mapOne lowerCode e) f h

def imageOne (x : Term n) :
    Proof Δ (.eq (imageOf Commute.targetLift (Single.one x))
      (Single.one (.unary Commute.targetLift x))) :=
  (imageCons _ x .zero).eqTrans (mapTwo .nodeCode (.refl _) (imageNil _))

variable {xs : Fin 2 → Term n} {p v b u f : Program 2}

def singletonEq (e : Proof Δ (.eq (.app p xs) x)) :
    Proof Δ (.eq (.app (single p) xs) (Single.one x)) :=
  binaryComp .nodeCode _ _ xs e (numeralEquation xs 0)

def flip (paths : Paths q) (e : Proof Δ (.eq (.app p xs) x))
    (c : Proof Δ (.eq (.app v xs) g)) (mem : Proof Δ (present g (twice x)))
    (ok : Proof Δ (rawAt q (.app f xs) (Single.one x))) :
    Proof Δ (rawAt q (.app (flipP p v f) xs) g) := by
  have larger := binaryComp .nodeCode _ _ xs e c
  have h := Single.weaken (p := f) paths.keep (.refl _) larger (presentHead _ _) ok
  have out := buildCell 1 (fixedEq 5 e) c (u := Source.weakenP f (cons p v))
    (.refl _) (numeralEquation xs 0)
  exact transport ((mapOne lowerCode out).eqTrans (lowerNeg _ _ _)) (.refl _)
    (lowerDoubleIntro paths.cuts paths.clashes mem h)

def openBinder (paths : Paths q)
    (body : Proof Δ (.eq (.app p xs) a)) (ex : Proof Δ (.eq (.app v xs) (tagTerm 10 a)))
    (lift : Proof Δ (.eq (.app u xs) (.unary Commute.targetLift (tagTerm 10 a))))
    (child : Proof Δ (.eq (.app f xs) l)) (ok : Proof Δ (rawAt q l (Single.one a))) :
    Proof Δ (rawAt q (.app (witnessP p (single v)
      (Source.weakenP f (cons p (single u)))) xs) (Single.one (tagTerm 10 a))) := by
  have h := Single.weaken paths.keep child (binaryComp .nodeCode _ _ xs body (singletonEq lift))
    (presentHead _ _) ok
  have c := mapTwo .nodeCode (Proof.refl a) (imageOne (Δ := Δ) (tagTerm 10 a))
  have out := buildCell 1 (fixedEq 6 body) (singletonEq ex)
    (u := Source.weakenP f (cons p (single u))) (.refl _) (numeralEquation xs 0)
  exact transport ((mapOne lowerCode out).eqTrans (lowerWitness _ _ _)) (.refl _)
    (witnessIntro paths.witness (presentHead _ _) (transport (.refl _) c h))

def scopeStep (h : Proof Δ (fitsAt (.unary .succ d) a)) :
    Proof Δ (fitsAt d (existsCode (negCode a))) :=
  formExists (liveEq (negScope _ _).symmEq h)

def allScope (h : Proof Δ (fitsAt (.unary .succ d) a)) :
    Proof Δ (fitsAt d (allCode a)) :=
  liveEq (negScope _ _).symmEq (scopeStep h)

def binder (paths : Paths q) (e : Proof Δ (.eq (.app p xs) a))
    (child : Proof Δ (.eq (.app f xs) l))
    (sc : Proof Δ (fitsAt (.unary .succ d) a)) (ok : Proof Δ (rawAt q l (goalCtx a))) :
    Proof Δ (rawAt q (.app (addBinder p f) xs) (goalCtx (allCode a))) := by
  let z := existsCode (negCode a)
  have neg := fixedEq 2 e
  have ex := fixedEq 4 neg
  have b := unaryComp (Source.render templates) _ xs neg
  have v := (unaryComp (Source.render templates) _ xs ex).eqTrans (renderExists _)
  have lift := (unaryComp (Source.render templates) _ xs
    (unaryComp formulaLift _ xs ex)).eqTrans ((Commute.liftFormula (scopeStep sc)).eqTrans
      (mapOne Commute.targetLift (renderExists _)))
  have prior := openBinder paths b v lift child ok
  have g := unaryComp (Source.render templates) _ xs (fixedEq 2 (fixedEq 2 ex))
  have h := (renderTwice (Δ := Δ) z).eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (renderExists _)))
  have mem := memTransport (.refl (goalCtx (allCode a))) h.symmEq (presentHead _ _)
  exact flip paths v (singletonEq g) mem prior

end TreeScan.Close
end TimeTravelZF.Aux.Replay.Numeric.Internal
