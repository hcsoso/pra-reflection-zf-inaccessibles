import TimeTravelZF.TotalFrame

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Env
open Script.Scan
variable {x y i t d : Term n}

def readMap (h : Proof Δ (.eq x y)) (i : Term n) :
    Proof Δ (.eq (get x i) (get y i)) := mapTwo getDefault h (.refl _)

variable {w u v : Term n}

/-- A fresh representative at zero shifts every earlier lookup,
including the default value beyond the end of the saved list. -/
def reads (h : Proof Δ (.eq (obj u) (push v (obj w)))) (i : Term n) :
    Proof Δ (.conj (.eq (.binary objectAt u .zero) v)
      (.eq (.binary objectAt u (.unary .succ i)) (.binary objectAt w i))) :=
  .conjIntro ((objectEq _ _).eqTrans ((readMap h _).eqTrans (first _ _)))
    ((objectEq _ _).eqTrans ((readMap h _).eqTrans
      ((next _ _ _).eqTrans (objectEq _ _).symmEq)))

def saveReads (w v fields i : Term n) :
    Proof Δ (.conj (.eq (.binary objectAt (saved w v fields) .zero) v)
      (.eq (.binary objectAt (saved w v fields) (.unary .succ i)) (.binary objectAt w i))) :=
  reads (.conjLeft (saveEq _ _ _)) i

def objectReads (w v i : Term n) :
    Proof Δ (.conj (.eq (.binary objectAt (extended false w v) .zero) v)
      (.eq (.binary objectAt (extended false w v) (.unary .succ i)) (.binary objectAt w i))) :=
  reads (.conjLeft (extendEq false _ _)) i

def numberReads (w v i : Term n) :
    Proof Δ (.eq (.binary objectAt (extended true w v) i) (.binary objectAt w i)) :=
  (objectEq _ _).eqTrans ((readMap (.conjLeft (extendEq true w v)) i).eqTrans
    (objectEq _ _).symmEq)

def numberEq (w t : Term n) : Proof Δ (.eq (.binary numberAt w t)
    (.binary numberValue t (nums w))) := by
  let ys : Fin 2 → Term n := Fin.cases w (Fin.cases t Fin.elim0)
  exact binaryComp numberValue (.proj 1) _ ys (.equation (.proj 1 ys))
    (unaryComp .rightCode _ ys (unaryComp bindings _ ys (.equation (.proj 0 ys))))

def unchangedNumbers (w v t : Term n) :
    Proof Δ (.eq (.binary numberAt (extended false w v) t) (.binary numberAt w t)) :=
  (numberEq _ _).eqTrans ((mapTwo numberValue (.refl _) (.conjRight (extendEq false w v))).eqTrans
    (numberEq _ _).symmEq)

def resetNumbers (w v fields t : Term n) :
    Proof Δ (.eq (.binary numberAt (saved w v fields) t) (.binary numberValue t .zero)) :=
  (numberEq _ _).eqTrans (mapTwo numberValue (.refl _) (.conjRight (saveEq w v fields)))

def initialReads (kind key data i : Term n) :
    Proof Δ (.eq (.binary objectAt (packed kind key data (.binary .pairCode .zero .zero)) i) .zero) :=
  (objectEq _ _).eqTrans ((readMap (.conjLeft (unpack (.refl _))) i).eqTrans (empty i))

end TreeScan.Env

end TimeTravelZF.Aux.Replay.Numeric.Internal
