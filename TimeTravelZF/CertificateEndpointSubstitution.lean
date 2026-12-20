import TimeTravelZF.CertificateEndpointEquality

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Assembly
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)} {w g a b x y t p q d : Term n}
variable {u v s : Program 2}

def replacement (w g a x p q : Term n) :=
  row w g (instanceOf a x) 14 (cons a (cons p q))

def equationChild (a q b : Term n) (h : Proof Δ (checked p w g (equals x y))) :
    Proof Δ (reads Base.proofStep Base.Substitutions.eqRow
      (row w g b 14 (cons a (cons p q))) (seq w g (equals x y))) := by
  let s := Base.proofStep
  let z := row w g b 14 (cons a (cons p q))
  have enter := MP.descend (nodeRightGap (Δ := Δ) (seq w g b)
    (cons (.numeral 14) (cons a (cons p q)))) (nodeRightGap (.numeral 14) _)
  have kids := MP.right (dataAt (Δ := Δ) s w g b 14 (cons a (cons p q)))
  exact (ternaryComp .readTable _ _ _ (atRow s z) (root s z) (tableAt s z)
    (MP.left kids)).eqTrans ((TreeScan.readBelow s
      (MP.descend enter (MP.descend (nodeRightGap a _) (nodeGap p q)))).eqTrans h)

def originChild (a p b : Term n) (h : Proof Δ (checked q w g x)) :
    Proof Δ (reads Base.proofStep Base.Substitutions.origin
      (row w g b 14 (cons a (cons p q))) (seq w g x)) := by
  let s := Base.proofStep
  let z := row w g b 14 (cons a (cons p q))
  have enter := MP.descend (nodeRightGap (Δ := Δ) (seq w g b)
    (cons (.numeral 14) (cons a (cons p q)))) (nodeRightGap (.numeral 14) _)
  have kids := MP.right (dataAt (Δ := Δ) s w g b 14 (cons a (cons p q)))
  exact (ternaryComp .readTable _ _ _ (atRow s z) (root s z) (tableAt s z)
    (MP.right kids)).eqTrans ((TreeScan.readBelow s
      (MP.descend enter (MP.descend (nodeRightGap a _) (nodeRightGap p q)))).eqTrans h)

def replaceRow (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (well (.unary .succ w) a))
    (out : Proof Δ (well w (instanceOf a y))) (eq : Proof Δ (checked p w g (equals x y)))
    (src : Proof Δ (checked q w g (instanceOf a x))) :
    Proof Δ (checked (replacement w g a y p q) w g (instanceOf a y)) := by
  let b := instanceOf a y
  have l := equationChild a q b eq
  have r := originChild a p b src
  have body := MP.right (MP.right l)
  have i := MP.left (MP.right body)
  have j := MP.right (MP.right body)
  have f := MP.left (dataAt (Δ := Δ) Base.proofStep w g b 14 (cons a (cons p q)))
  have v := (binaryComp Sentence.valid _ _ _ f (freshAt _ _ _ _ _)).eqTrans ok
  have inst := binaryComp Substitution.instantiate _ _ _ f i
  have dest := binaryComp Substitution.instantiate _ _ _ f j
  exact install (j := 14) (by decide) ctx out
    (bothEq (expectEq v (constantAt 1 _))
      (bothEq (expectEq l (lineAt (eqRead i j)))
        (bothEq (expectEq r (lineAt inst)) (expectEq (goalAt _ _ _ _ _ _) dest))))

def qfree (a : Term n) := Formula.eq (.unary Base.qTest a) .one
def nextFormula (a : Term n) := Term.unary Substitution.successor a

def inductionRow (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (well (.unary .succ w) a))
    (free : Proof Δ (qfree a)) (init : Proof Δ (checked p w g (instanceOf a zeroCode)))
    (step : Proof Δ (checked q (.unary .succ w) (outerCtx g) (arrow a (nextFormula a)))) :
    Proof Δ (checked (row w g (bind a) 17 (cons p q)) w g (bind a)) := by
  have l := readLeft 17 q (bind a) init
  have r := readRemote w g 17 p (bind a) step
  have e := goalAt (Δ := Δ) Base.proofStep w g (bind a) 17 (cons p q)
  have f := MP.right e
  have v := (unaryComp Base.qTest _ _ f).eqTrans free
  have inst := binaryComp Substitution.instantiate _ _ _ f (constantAt Base.Equations.literal _)
  have adv := arrowEq f (unaryComp Substitution.successor _ _ f)
  exact install (j := 17) (by decide) ctx (allOk ok)
    (bothEq (expectEq (MP.left e) (constantAt 4 _)) (bothEq (expectEq v (constantAt 1 _))
      (bothEq (expectEq l (lineAt inst))
        (expectEq r (pairAt (freshAt _ _ _ _ _) (pairAt (outerAt _ _ _ _ _) adv))))))

end TimeTravelZF.Arithmetic.Certificate.Assembly
