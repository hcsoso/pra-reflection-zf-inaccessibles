import TimeTravelZF.AnchorPaste

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Anchor
open Script.Scan Grid Birth
variable {s N g h x y t a b c d i j r u v z k m : Term n}

def growthStep : Program 3 :=
  let p : Program 3 := .proj 0
  let k := rightCode.apply₁ (rightCode.apply₁ (pred.apply₁ p))
  ifZero.apply₃ (leftCode.apply₁ (pred.apply₁ p)) (add.apply₂ (add.apply₂ k k) (.proj 1)) (.proj 1)

def total (g : Term n) := Term.binary drawGrowth g .zero
def span (g : Term n) := plus (.numeral 2) (total g)
def index (s g : Term n) := Term.binary retainedBase s g

def totalNil : Proof Δ (.eq (total .zero) .zero) :=
  (foldNil (constNat 1 0) growthStep .zero).eqTrans (.equation (.zero _))

def totalDraw (x k g : Term n) :
    Proof Δ (.eq (total (push (action x k) g)) (plus (plus k k) (total g))) := by
  let ys := input (action x k) (total g) .zero
  have p : Proof Δ (.eq (.app (.proj 0) ys) (action x k)) := .equation (.proj 0 ys)
  have tag := (firstEq p).eqTrans (headEq _ _)
  have body := (moreEq p).eqTrans (tailEq _ _)
  have len := (unaryComp .rightCode _ ys body).eqTrans (pairFields.right _ _)
  exact (foldCons (constNat 1 0) growthStep _ _ _).eqTrans (takeZero _ _ _ ys tag
    (binaryComp .add _ (.proj 1) ys (binaryComp .add _ _ ys len len) (.equation (.proj 1 ys))))

def totalTrip (x z y t j g : Term n) :
    Proof Δ (.eq (total (push (Travel.move x z y t j) g)) (total g)) := by
  let ys := input (Travel.move x z y t j) (total g) .zero
  have p : Proof Δ (.eq (.app (.proj 0) ys) (Travel.move x z y t j)) := .equation (.proj 0 ys)
  have tag := (firstEq p).eqTrans (headEq _ _)
  exact (foldCons (constNat 1 0) growthStep _ _ _).eqTrans
    (takeSucc _ _ (.proj 1) ys tag (.equation (.proj 1 ys)))

def widthEq (s : Term n) : Proof Δ (.eq (.unary boardWidth s) (count s)) := by
  let ys : Fin 1 → Term n := Fin.cases s Fin.elim0
  exact unaryComp Lists.size _ ys (unaryComp .leftCode .rightCode ys (.refl _))

def read (s g : Term n) : Proof Δ (.eq (index s g) (.binary .sub (count s) (span g))) := by
  let ys : Fin 2 → Term n := Fin.cases s (Fin.cases g Fin.elim0)
  have p : Proof Δ (.eq (.app (.proj 0) ys) s) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 1) ys) g) := .equation (.proj 1 ys)
  exact binaryComp .sub _ _ ys ((unaryComp boardWidth _ ys p).eqTrans (widthEq s))
    (binaryComp .add _ _ ys (numeralEquation ys 2)
      (binaryComp drawGrowth _ _ ys q (numeralEquation ys 0)))

def readAt (e : Proof Δ (.eq (count s) (plus (span g) i))) :
    Proof Δ (.eq (index s g) i) :=
  (read s g).eqTrans ((mapTwo .sub e (.refl _)).eqTrans (cancelFirst _ _))

def swap (x y z : Term n) : Proof Δ (.eq (plus x (plus y z)) (plus y (plus x z))) :=
  (addAssoc _ _ _).symmEq.eqTrans ((mapTwo .add (addComm _ _) (.refl _)).eqTrans (addAssoc _ _ _))

def spanDraw (x k g : Term n) :
    Proof Δ (.eq (span (push (action x k) g)) (plus (span g) (plus k k))) :=
  (mapTwo .add (.refl _) (totalDraw x k g)).eqTrans
    ((mapTwo .add (.refl _) (addComm _ _)).eqTrans (addAssoc _ _ _).symmEq)

def drawWidth (N x k : Term n) (h : Proof Δ (.eq (count s) (plus (span g) i))) :
    Proof Δ (.eq (count (output N s x k)) (plus (span (push (action x k) g)) i)) :=
  (outputCount _ _ _ _).eqTrans ((addAssoc _ _ _).eqTrans
    ((mapTwo .add h (.refl _)).eqTrans ((addAssoc _ _ _).eqTrans
      ((mapTwo .add (.refl _) (addComm _ _)).eqTrans
        ((addAssoc _ _ _).symmEq.eqTrans (mapTwo .add (spanDraw _ _ _).symmEq (.refl _)))))))

def tripWidth (a d u v x z y t j : Term n) (h : Proof Δ (.eq (count s) (plus (span g) i))) :
    Proof Δ (.eq (count (result s a d u v j z))
      (plus (span (push (Travel.move x z y t j) g)) (plus (width u) i))) :=
  (countTrip _ _ _ _ _ _ _).eqTrans ((mapTwo .add (.refl _) h).eqTrans
    ((swap _ _ _).eqTrans (mapTwo .add (mapTwo .add (.refl _) (totalTrip _ _ _ _ _ _).symmEq)
      (.refl _))))

end TreeScan.Travel.Anchor

end TimeTravelZF.Aux.Replay.Numeric.Internal
