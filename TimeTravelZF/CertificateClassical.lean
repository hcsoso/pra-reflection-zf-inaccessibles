import TimeTravelZF.CertificateConnective

/-! Arithmetic certificates used in the last classical inference.
No assumption is made on the complexity of the encoded conclusion. -/
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Assembly
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)} {w g a b p q x y z : Term n}
variable {s u v : Program 2} {j : Nat}

def expectEq (l : Proof Δ (reads s u p x)) (r : Proof Δ (reads s v p x)) :
    Proof Δ (reads s (Base.expect u v) p .one) :=
  matched l r (constantAt 1 (atRow s p))

def bothEq (l : Proof Δ (reads s u p .one)) (r : Proof Δ (reads s v p .one)) :
    Proof Δ (reads s (Base.both u v) p .one) :=
  matched l (constantAt 1 _) r

def arrowEq (l : Proof Δ (reads s u p a)) (r : Proof Δ (reads s v p b)) :
    Proof Δ (reads s (Base.binary 3 u v) p (arrow a b)) :=
  binaryComp .nodeCode _ _ (atRow s p) (constantAt 3 _) (binaryComp .nodeCode _ _ _ l r)

def firstEq (h : Proof Δ (reads s u p (arrow a b))) :
    Proof Δ (reads s (Base.first u) p a) := MP.left (MP.right h)
def secondEq (h : Proof Δ (reads s u p (arrow a b))) :
    Proof Δ (reads s (Base.second u) p b) := MP.right (MP.right h)

def peirceForm (a : Term n) := arrow (arrow (neg a) a) a
def peirceCode (w g a : Term n) := row w g (peirceForm a) 10 .zero

def peirce (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (well w a)) :
    Proof Δ (checked (peirceCode w g a) w g (peirceForm a)) := by
  let s := Base.proofStep
  let b := peirceForm a
  let p := peirceCode w g a
  have e := goalAt (Δ := Δ) s w g b 10 .zero
  have right := secondEq e
  have falsePart := secondEq (firstEq (firstEq e))
  have built := arrowEq (arrowEq (arrowEq right falsePart) right) right
  have zero : Proof Δ (reads s (.zero 2) p .zero) := .equation (.zero (atRow s p))
  exact install (j := 10) (by decide) ctx (arrowOk (arrowOk (negOk ok) ok) ok)
    (bothEq (expectEq (dataAt s w g b 10 .zero) zero) (expectEq e built))

def firstCode (w g a : Term n) := row w (cons a g) a 0 .zero
def premise (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (well w a)) :
    Proof Δ (checked (firstCode w g a) w (cons a g) a) := by
  let s := Base.proofStep
  let p := firstCode w g a
  let xs := atRow s p
  have d := dataAt (Δ := Δ) s w (cons a g) a 0 .zero
  have c := ctxAt (Δ := Δ) s w (cons a g) a 0 .zero
  let ys : Fin 1 → Term n := Fin.cases (cons a g) Fin.elim0
  have e : Proof Δ (.eq (.binary Base.drop .zero (cons a g)) (cons a g)) :=
    (recBase _ (.proj 0) (rhs (.proj 1))).eqTrans
      (.equation (.proj 0 ys))
  have cell := (binaryComp Base.drop _ _ xs d c).eqTrans e
  exact install (j := 0) (by decide) (extendEnv ok ctx) ok
    (expectEq (MP.left cell) (goalAt s w (cons a g) a 0 .zero))

def singleRead (j : Nat) (w g a p : Term n) :
    Proof Δ (reads Base.proofStep Base.single (row w g a j p) (.unary (course Base.proofStep) p)) := by
  let s := Base.proofStep
  let z := row w g a j p
  let xs := atRow s z
  exact (ternaryComp .readTable _ _ _ xs (root s z) (tableAt s z) (dataAt s w g a j p)).eqTrans
    (TreeScan.readBelow s (MP.descend (nodeRightGap _ _) (nodeRightGap _ _)))

def absurdCode (w g a p : Term n) := row w g a 9 p
def explode (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (well w a))
    (h : Proof Δ (checked p w g bottom)) : Proof Δ (checked (absurdCode w g a p) w g a) := by
  let s := Base.proofStep
  let xs := atRow s (absurdCode w g a p)
  have e := (singleRead (Δ := Δ) 9 w g a p).eqTrans h
  have zero : Proof Δ (.eq (.app (constNat 2 (Coding.node 0 0)) xs) bottom) := by
    have z : Proof Δ (.eq (.binary .nodeCode .zero .zero) .one) := by
      refine (nodeEq _ _).eqTrans (mapOne .succ ?_)
      refine (pairOpen .zero .zero).eqTrans ?_
      refine (mapThree .ifZero (subZero .zero) (.refl _) (.refl _)).eqTrans ?_
      exact (zeroBranch _ _).eqTrans ((addZero _).eqTrans ((addZero _).eqTrans (mulZero _)))
    exact (constantAt 1 xs).eqTrans z.symmEq
  have goal := binaryComp .nodeCode _ _ xs (widthAt (Δ := Δ) s w g a 9 p)
    (binaryComp .nodeCode _ _ xs (ctxAt s w g a 9 p) zero)
  exact install (j := 9) (by decide) ctx ok (expectEq e goal)

def introArithmetic (ctx : Proof Δ (envOk w g)) (oa : Proof Δ (well w a))
    (ob : Proof Δ (well w b)) (h : Proof Δ (checked p w (cons a g) b)) :
    Proof Δ (checked (row w g (arrow a b) 1 p) w g (arrow a b)) := by
  let z := row w g (arrow a b) 1 p
  have e := (singleRead (Δ := Δ) 1 w g (arrow a b) p).eqTrans h
  have d := (unaryComp discharge _ (atRow Base.proofStep z) e).eqTrans (dischargeEq w g a b)
  exact install (j := 1) (by decide) ctx (arrowOk oa ob)
    (expectEq d (headerAt _ w g (arrow a b) 1 p))

end TimeTravelZF.Arithmetic.Certificate.Assembly