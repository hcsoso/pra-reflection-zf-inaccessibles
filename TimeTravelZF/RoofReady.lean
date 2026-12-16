import TimeTravelZF.RoofReserve

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Birth
open Script.Scan Grid
variable {s N g h x y t a b c d i j r u v : Term n}

def graphEq (N s t : Term n) :
    Proof Δ (.eq (graph (born N s t)) (fst (update s t))) := by
  have rest := (mapOne .rightCode (board (Δ := Δ) N s t)).eqTrans (pairFields.right _ _)
  exact mapOne .leftCode ((mapOne .leftCode rest).eqTrans (pairFields.left _ _))

def updateEq (s t : Term n) :
    Proof Δ (.eq (update s t) (sat (.unary .succ (count s)) (fst (diagram s))
      (cat (snd (diagram s)) (.ternary Diagram.birthEdges (dots s) (snd (diagram s)) t)))) := by
  let ys := input (dots s) (diagram s) t
  have ds : Proof Δ (.eq (.app (.proj 0) ys) (dots s)) := .equation (.proj 0 ys)
  have dg : Proof Δ (.eq (.app (.proj 1) ys) (diagram s)) := .equation (.proj 1 ys)
  have base : Proof Δ (.eq (.app (.proj 2) ys) t) := .equation (.proj 2 ys)
  have down := unaryComp .rightCode _ ys dg
  exact ternaryComp Diagram.saturate _ _ _ ys
    (unaryComp .succ _ ys (unaryComp Lists.size _ ys ds)) (unaryComp .leftCode _ ys dg)
    (binaryComp Lists.append _ _ ys down (ternaryComp Diagram.birthEdges _ _ _ ys ds down base))

def liveRefl (key : Proof Δ (slot (dots (born N s t)) y a)) :
    Proof Δ (same (born N s t) y y) :=
  changeMem ((graphEq N s t).eqTrans (mapOne .leftCode (updateEq s t)))
    (reflexive _ _ (replaceBound (countNext _ _ _) (.refl _) (inside key)))

def ready (s : Term n) (budget : Proof Δ (Internal.lower N .one)) :
    Return Δ N (two N s) (count s) (.unary .succ (count s)) (count s)
      (fresh N s) (mark N s) (snd (roof N s)) (fresh N s) (count s) :=
  (reserve N s).ready budget (liveRefl (located N s).key)

def immediate (s frame deps arg : Term n) (budget : Proof Δ (Internal.lower N .one)) :
    Proof Δ (.conj
      (.eq (runCall N (two N s) (denial (count s) (.unary .succ (count s)) frame deps) arg)
        (.unary .succ (result (two N s) (fresh N s) (mark N s) (snd (roof N s))
          (fresh N s) (count s) (.unary .succ (count s)))))
      (.eq (snd (call (two N s) (denial (count s) (.unary .succ (count s)) frame deps) arg))
        (restored frame deps arg (count s)))) :=
  (ready s budget).execute frame deps arg

end TreeScan.Travel.Birth

end TimeTravelZF.Aux.Replay.Numeric.Internal
