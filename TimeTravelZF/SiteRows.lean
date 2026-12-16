import TimeTravelZF.SiteScan

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Placement
open Script.Scan Anchor Lowering Exit Reindex
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

variable {ys : Fin 2 → Term n} {q q₁ q₂ : Program 2}

def expose (t : Term n)
    (h : Proof Δ (.eq (.unary .rightCode (.unary .rightCode
      (.app summaryStep (summaryArgs t)))) x)) : Proof Δ (.eq (entries t) x) :=
  (entriesEq t).eqTrans ((mapOne .rightCode (mapOne .rightCode (summaryOpen t))).eqTrans h)

def pass {f : Term n → Term n} (i j : Nat)
    (cong : ∀ {a b : Term n}, Proof Δ (.eq a b) → Proof Δ (.eq (f a) (f b)))
    (tag : Proof Δ (.eq (.app q ys) (.numeral (i+j))))
    (h : Proof Δ (.eq (f (.app q₂ ys)) x)) :
    Proof Δ (.eq (f (.app (ifLt q (constNat 2 i) q₁ q₂) ys)) x) :=
  (cong (skipLt i j q₁ tag (.refl _))).eqTrans h

def stop {f : Term n → Term n} (i : Nat)
    (cong : ∀ {a b : Term n}, Proof Δ (.eq a b) → Proof Δ (.eq (f a) (f b)))
    (tag : Proof Δ (.eq (.app q ys) (.numeral i)))
    (h : Proof Δ (.eq (f (.app q₁ ys)) x)) :
    Proof Δ (.eq (f (.app (ifLt q (constNat 2 (i+1)) q₁ q₂) ys)) x) :=
  (cong (takeLt i q₂ tag (.refl _))).eqTrans h

def rest (x : Term n) := Term.unary .rightCode x
def last (x : Term n) := rest (rest x)
def restMap (e : Proof Δ (.eq a b)) : Proof Δ (.eq (rest a) (rest b)) := mapOne .rightCode e
def lastMap (e : Proof Δ (.eq a b)) : Proof Δ (.eq (last a) (last b)) := restMap (restMap e)

def peel (h : Proof Δ (.eq (rest (.app q₂ ys)) x)) :
    Proof Δ (.eq (last (.app (pairCode.apply₂ q₁ q₂) ys)) x) :=
  (restMap (second q₁ (.refl (.app q₂ ys)))).eqTrans h

def oneRows (u g l : Term n) :
    Proof Δ (.eq (entries (Stock.cellTerm .one u g l .zero)) (entries l)) := by
  have h := summaryFields (Δ := Δ) .one u g l .zero
  apply expose
  apply pass (f := last) 1 0 lastMap h.shape
  apply stop (f := last) 1 lastMap h.shape
  apply peel
  exact (restMap (unaryComp .rightCode _ _ h.left)).eqTrans (entriesEq _).symmEq

def splitRows (u g l r : Term n) :
    Proof Δ (.eq (entries (Stock.cellTerm (.numeral 2) u g l r))
      (cat (entries l) (entries r))) := by
  have h := summaryFields (Δ := Δ) (.numeral 2) u g l r
  apply expose
  apply pass (f := last) 1 1 lastMap h.shape
  apply pass (f := last) 2 0 lastMap h.shape
  apply peel
  apply stop (f := rest) 2 restMap h.shape
  apply second
  exact binaryComp Lists.append _ _ _ (childEntries h.left) (childEntries h.right)

def cutRows (u g l r : Term n) :
    Proof Δ (.eq (entries (Stock.cellTerm (.numeral 3) u g l r))
      (push l (cat (entries l) (entries r)))) := by
  have h := summaryFields (Δ := Δ) (.numeral 3) u g l r
  apply expose
  apply pass (f := last) 1 2 lastMap h.shape
  apply pass (f := last) 2 1 lastMap h.shape
  apply peel
  apply pass (f := rest) 3 0 restMap h.shape
  apply second
  exact binaryComp .nodeCode _ _ _ h.child
    (binaryComp Lists.append _ _ _ (childEntries h.left) (childEntries h.right))

end TreeScan.Travel.Placement

end TimeTravelZF.Aux.Replay.Numeric.Internal
