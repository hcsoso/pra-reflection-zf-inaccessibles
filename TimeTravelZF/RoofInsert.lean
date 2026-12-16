import TimeTravelZF.RoofSequence

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Birth
open Script.Scan Grid
variable {s N g h x y t a b c d i j r u v : Term n}

def insStep : Program 2 :=
  let s := leftCode.apply₁ (Program.proj (n := 2) 0)
  let x := rightCode.apply₁ (Program.proj (n := 2) 0)
  pairCode.apply₂ (Program.birth.apply₃ (.proj 1) s (succ.apply₁ x))
    (Lists.size.apply₁ (leftCode.apply₁ (rightCode.apply₁ s)))

def acc (N st k : Term n) := Term.ternary (Draw.repeatStep insStep) k st N
def ins (N st k : Term n) := Term.ternary Draw.insertRun k st N
def baseAt (N st k : Term n) := Term.unary .succ (snd (acc N st k))

def projIns (N st k : Term n) : Proof Δ (.eq (ins N st k) (fst (acc N st k))) :=
  unaryComp .leftCode (Draw.repeatStep insStep)
    (Fin.cases k (Fin.cases st (Fin.cases N Fin.elim0))) (.refl _)

def insZero (N st : Term n) : Proof Δ (.eq (ins N st .zero) (fst st)) := by
  let ys : Fin 2 → Term n := Fin.cases st (Fin.cases N Fin.elim0)
  have e : Proof Δ (.eq (acc N st .zero) st) :=
    (Proof.equation (.recZero (.proj 0) (insStep.apply₂ (.proj 1) (.proj 3)) ys)).eqTrans
      (.equation (.proj 0 ys))
  exact (projIns _ _ _).eqTrans (mapOne .leftCode e)

def accNext (N st k : Term n) :
    Proof Δ (.eq (acc N st (.unary .succ k))
      (pair (born N (ins N st k) (baseAt N st k)) (count (ins N st k)))) := by
  let ys : Fin 2 → Term n := Fin.cases st (Fin.cases N Fin.elim0)
  let zs : Fin 4 → Term n := Fin.cases k (Fin.cases (acc N st k) ys)
  let ws : Fin 2 → Term n := Fin.cases (acc N st k) (Fin.cases N Fin.elim0)
  have e : Proof Δ (.eq (acc N st (.unary .succ k)) (.app insStep ws)) :=
    (Proof.equation (.recSucc (.proj 0) (insStep.apply₂ (.proj 1) (.proj 3)) ys k)).eqTrans
      (binaryComp insStep (.proj 1) (.proj 3) zs (.equation (.proj 1 zs)) (.equation (.proj 3 zs)))
  have p : Proof Δ (.eq (.app (.proj 0) ws) (acc N st k)) := .equation (.proj 0 ws)
  have q : Proof Δ (.eq (.app (.proj 1) ws) N) := .equation (.proj 1 ws)
  have a := (unaryComp .leftCode _ ws p).eqTrans (projIns _ _ _).symmEq
  exact e.eqTrans (binaryComp .pairCode _ _ ws
    (ternaryComp Program.birth _ _ _ ws q a (unaryComp .succ _ ws (unaryComp .rightCode _ ws p)))
    (unaryComp Lists.size _ ws (unaryComp .leftCode _ ws (unaryComp .rightCode _ ws a))))

def insNext (N st k : Term n) :
    Proof Δ (.eq (ins N st (.unary .succ k)) (born N (ins N st k) (baseAt N st k))) :=
  (projIns _ _ _).eqTrans ((mapOne .leftCode (accNext _ _ _)).eqTrans (pairFields.left _ _))

end TreeScan.Travel.Birth

end TimeTravelZF.Aux.Replay.Numeric.Internal
