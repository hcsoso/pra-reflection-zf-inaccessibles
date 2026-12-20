import TimeTravelZF.CertificateRecoverProjection

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Maximal
open Program PRLogic PRA Scan Assembly HistoryInduction Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)} {w b a c : Term n}

def liftBudget (b : Term n) := Term.binary Shift.expr b .zero

def liftBudgetOk (h : Proof Δ (expression w b)) :
    Proof Δ (expression (.unary .succ w) (liftBudget b)) := by
  have r := (Lifting.run (Δ := Δ) Lifting.localStep w .zero b).conjLeft.impElim
    ((mapTwo Expression.valid (.refl b) (addZero w)).eqTrans h)
  exact (mapTwo Expression.valid (.refl _) (mapOne .succ (addZero w).symmEq)).eqTrans r

variable (L : Language)

def admissible (b : Term n) :=
  equals (appCode (.numeral 2) (.numeral (program L.legal))
    (cons (successorCode (liftBudget b)) (cons Recover.fresh .zero))) (.numeral TI.unitCode)

def admissibleOk (h : Proof Δ (expression w b)) :
    Proof Δ (well (.unary .succ w) (admissible L b)) :=
  equalsOk (applicationOk (fixedSymbol L.legal)
    (consArgs (appOne .succ (liftBudgetOk h))
      (consArgs (variableOk (TreeScan.incBound (TreeScan.withinFromSub (zeroSub w))))
        (nilArgs _)))) (unitOk _)

def memberEq (b a : Term n) :
    Proof Δ (.eq (memberAt L b a) (conj (admissible L b) a)) := by
  let xs := slots b a
  have p : Proof Δ (.eq (.app (.proj 0) xs) b) := .equation (.proj 0 xs)
  have z := constantAt (Δ := Δ) 0 xs
  have one := constantAt (Δ := Δ) 1 xs
  have u := binaryComp Shift.expr _ _ xs p z
  have next := pairAt one (pairAt one
    (pairAt (constantAt (program .succ) xs) (pairAt u z)))
  have v := (constantAt (Δ := Δ) (TI.varCode 0) xs).eqTrans (nodeNumeral 0 0)
  have legal := pairAt one (pairAt (constantAt 2 xs)
    (pairAt (constantAt (program L.legal) xs) (pairAt next (pairAt v z))))
  exact binary 2 (binary 1 legal (constantAt TI.unitCode xs)) (.equation (.proj 1 xs))

def memberOk (h : Proof Δ (expression w b)) (p : Proof Δ (well (.unary .succ w) a)) :
    Proof Δ (well (.unary .succ w) (memberAt L b a)) :=
  Translation.moveWell (memberEq L _ _) (andOk (admissibleOk L h) p)

def projectStart (G : Template.Ambient Δ w) (h : Proof Δ (expression w b))
    (p : Proof Δ (well (.unary .succ w) a)) (r : Proof Δ (well (.unary .succ w) c))
    (major : Template.Row Δ w (G.tail 0) (existsCode (conj c (conj (admissible L b) a)))) :
    Template.Row Δ w (G.tail 0) (start L b a) :=
  (Template.projectExists G r (andOk (admissibleOk L h) p) major).cast
    (mapTwo .nodeCode (.refl _) (memberEq L b a).symmEq)

end TimeTravelZF.Arithmetic.Certificate.Maximal
