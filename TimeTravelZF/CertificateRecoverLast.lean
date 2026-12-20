import TimeTravelZF.CertificateRecoverSeed

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Maximal
open Program PRLogic PRA Scan Assembly HistoryInduction Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)} {w b a c : Term n}

def pairLiteral (i j : Nat) (h : Proof Δ (.eq (.numeral i) a)) (r : Proof Δ (.eq (.numeral j) b)) :
    Proof Δ (.eq (.numeral (node i j)) (cons a b)) :=
  (nodeNumeral i j).eqTrans (mapTwo .nodeCode h r)

variable (L : Language)

def edgeNumber :=
  TI.isOne (TI.binaryApp (program L.proper) (TI.varCode 1) (TI.varCode 0))

def edge : Term n :=
  equals (appCode (.numeral 2) (.numeral (program L.proper))
    (cons (Recover.ref .one) (cons Recover.fresh .zero))) (.numeral TI.unitCode)

def edgeEq : Proof Δ (.eq (.numeral (edgeNumber L)) (edge L : Term n)) := by
  let f := program L.proper
  let i := TI.varCode 1
  let j := TI.varCode 0
  have u := pairLiteral (Δ := Δ) j 0 (nodeNumeral 0 0) (.refl .zero)
  have v := pairLiteral i (node j 0) (nodeNumeral 0 1) u
  have e := pairLiteral f (node i (node j 0)) (.refl _) v
  have a := pairLiteral 2 (node f (node i (node j 0))) (.refl _) e
  have t := pairLiteral 1 (node 2 (node f (node i (node j 0)))) (.refl _) a
  have p := pairLiteral (TI.binaryApp f i j) TI.unitCode t (.refl _)
  exact pairLiteral 1 (node (TI.binaryApp f i j) TI.unitCode) (.refl _) p

def edgeOk (w : Term n) :
    Proof Δ (well (.unary .succ (.unary .succ w)) (edge L)) := by
  have h := TreeScan.incBound (TreeScan.withinFromSub (zeroSub (Δ := Δ) w))
  exact equalsOk (applicationOk (fixedSymbol L.proper)
    (consArgs (variableOk (TreeScan.incBound h))
      (consArgs (variableOk (withinNext h)) (nilArgs _)))) (unitOk _)

def further (b a : Term n) := Term.binary (TI.moreP L) b a

def extension (b a : Term n) :=
  existsCode (conj (edge L) (.binary Shift.form (memberAt L b a) .one))

def furtherEq (b a : Term n) : Proof Δ (.eq (further L b a) (extension L b a)) := by
  let xs := slots b a
  have u := (constantAt (Δ := Δ) (edgeNumber L) xs).eqTrans (edgeEq L)
  have m : Proof Δ (.eq (.app (TI.memberP L) xs) (memberAt L b a)) := .refl _
  exact pairAt (constantAt 5 xs) (binary 2 u (binaryComp Shift.form _ _ xs m (constantAt 1 xs)))

def furtherOk (h : Proof Δ (expression w b)) (p : Proof Δ (well (.unary .succ w) a)) :
    Proof Δ (well (.unary .succ w) (further L b a)) :=
  Translation.moveWell (furtherEq L b a)
    (exOk (andOk (edgeOk L w) (Template.underExists (memberOk L h p))))

def finalOk (h : Proof Δ (expression w b)) (p : Proof Δ (well (.unary .succ w) a)) :
    Proof Δ (well (.unary .succ w) (finalRow L b a)) :=
  andOk (memberOk L h p) (negOk (furtherOk L h p))

end TimeTravelZF.Arithmetic.Certificate.Maximal
