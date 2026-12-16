import TimeTravelZF.KeepWitness

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Reindex
open Script.Scan Anchor Lowering Exit
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f : Term n}

variable {q : Nat} {ys : Fin 3 → Term n} {test yes : Program 3}

def underLimit (limit : Nat) (lt : q < limit) (no : Program 3)
    (e : Proof Δ (.eq (.app test ys) (.numeral q))) (h : Proof Δ (.eq (.app yes ys) x)) :
    Proof Δ (.eq (.app (ifLt test (constNat 3 limit) yes no) ys) x) := by
  let diff := limit - q - 1
  have gap : q + (diff + 1) = limit := by unfold diff; omega
  have n : Proof Δ (.eq (.binary .add (.numeral q) (.numeral (diff + 1))) (.numeral limit)) := by
    simpa only [gap] using (numeralSum (Δ := Δ) q (diff + 1))
  have pos := (binaryComp .sub _ _ ys (numeralEquation ys limit) e).eqTrans
    ((mapTwo .sub n.symmEq (.refl _)).eqTrans (cancelFirst _ _))
  exact takeSucc _ _ _ ys (i := .numeral diff) pos h

def dispatchLogic (extra : Program 3) (N p g s : Term n) (lt : q < 10)
    (live : Proof Δ (nonzeroTerm (fst c))) (op : Proof Δ (.eq (.unary opcode c) (.numeral q))) :
    Proof Δ (.eq (.ternary (directCode extra) N p (Anchor.packed g s c))
      (.ternary logicalCode N p (Anchor.packed g s c))) := by
  let ys := input N p (Anchor.packed g s c)
  have z : Proof Δ (.eq (.app (.proj 2) ys) (Anchor.packed g s c)) := .equation (.proj 2 ys)
  have ctl := secondField (secondField z)
  have head := (unaryComp .leftCode _ ys ctl).eqTrans (Proof.impElim (zeroCases _) live)
  have code := (unaryComp opcode _ ys ctl).eqTrans op
  exact takeSucc _ _ _ ys head (underLimit 10 lt _ code (.refl _))

def dispatchSpecial (extra : Program 3) (N p g s : Term n) (special : Proof Δ (.eq (fst c) .zero)) :
    Proof Δ (.eq (.ternary (directCode extra) N p (Anchor.packed g s c))
      (.ternary extra N p (Anchor.packed g s c))) := by
  let ys := input N p (Anchor.packed g s c)
  have z : Proof Δ (.eq (.app (.proj 2) ys) (Anchor.packed g s c)) := .equation (.proj 2 ys)
  have ctl := secondField (secondField z)
  exact takeZero _ _ _ ys ((unaryComp .leftCode _ ys ctl).eqTrans special) (.refl _)

def compiledTable (compiler : Program 1) (p : Term n) :=
  Term.unary tableCode (.unary compiler p)

def emitEq (compiler : Program 1) (exec : Program 3) (N p z : Term n) :
    Proof Δ (.eq (.ternary (emitTree compiler exec) N p z)
      (.ternary exec N (compiledTable compiler p) z)) := by
  let ys := input N p z
  exact ternaryComp exec (.proj 0) _ (.proj 2) ys (.equation (.proj 0 ys))
    (unaryComp tableCode _ ys (unaryComp compiler (.proj 1) ys (.equation (.proj 1 ys))))
    (.equation (.proj 2 ys))

def driver (compiler : Program 1) (extra : Program 3) := emitTree compiler (directCode extra)
def step (compiler : Program 1) (extra : Program 3) (N p z : Term n) :=
  Term.ternary (Numeric.advance (driver compiler extra)) N p z

def updateEq (exec : Program 3) (N p z : Term n) :
    Proof Δ (.eq (.ternary (Numeric.advance exec) N p z)
      (.ternary Numeric.update N z (.ternary exec N p z))) := by
  let ys := input N p z
  exact ternaryComp Numeric.update (.proj 0) (.proj 2) exec ys
    (.equation (.proj 0 ys)) (.equation (.proj 2 ys)) (.refl _)

def logicEq (compiler : Program 1) (extra : Program 3) (N p g s : Term n) (lt : q < 10)
    (live : Proof Δ (nonzeroTerm (fst c))) (op : Proof Δ (.eq (.unary opcode c) (.numeral q))) :
    Proof Δ (.eq (step compiler extra N p (Anchor.packed g s c))
      (Exit.advance N (compiledTable compiler p) (Anchor.packed g s c))) := by
  have cmd := (emitEq (Δ := Δ) compiler (directCode extra) N p (Anchor.packed g s c)).eqTrans
    (dispatchLogic _ _ _ _ _ lt live op)
  exact (updateEq _ _ _ _).eqTrans ((mapThree Numeric.update (.refl _) (.refl _) cmd).eqTrans
    (updateEq _ _ _ _).symmEq)

end TreeScan.Travel.Reindex

end TimeTravelZF.Aux.Replay.Numeric.Internal
