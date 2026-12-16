import TimeTravelZF.MultiRoute

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Multi
open Script.Scan Anchor Lowering Exit Reindex
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

def data (s g : Term n) := pair (index s g) (Birth.count s)
def metaData (q : Nat) (d ctx : Term n) := pair (push (.numeral q) d) ctx
def args (s g : Term n) (q : Nat) (d ctx w xs : Term n) :=
  input (data s g) (metaData q d ctx) (pair w xs)

def prepare (prep : Program 3) (N p g s shape : Term n) (q : Nat) (d ctx l r pc w xs : Term n) :
    Proof Δ (.eq (.app (prepared prep) (pr N p g s (ctl shape q d ctx l r pc w xs)))
      (.ternary afterCode N (pair p (.unary .succ s)) (.app prep (args s g q d ctx w xs)))) := by
  let c := ctl shape q d ctx l r pc w xs
  let ys := pr N p g s c
  have hn : Proof Δ (.eq (.app (.proj 0) ys) N) := .equation (.proj 0 ys)
  have hp : Proof Δ (.eq (.app (.proj 1) ys) p) := .equation (.proj 1 ys)
  have hz : Proof Δ (.eq (.app (.proj 2) ys) (Anchor.packed g s c)) := .equation (.proj 2 ys)
  have board := firstField (secondField hz)
  have read := secondField (secondField hz)
  have cell := (firstEq (firstField read)).eqTrans (headEq _ _)
  have header := (firstEq cell).eqTrans (headEq _ _)
  have md := secondField header
  have base := binaryComp retainedBase _ _ ys (value board) (firstField hz)
  have width := (unaryComp boardWidth _ ys (value board)).eqTrans (Anchor.widthEq _)
  have fstArg := binaryComp .pairCode _ _ ys base width
  exact ternaryComp afterCode _ _ _ ys hn (binaryComp .pairCode _ _ ys hp board)
    (ternaryComp prep _ _ _ ys fstArg md (secondField read))

variable {q : Nat} {prep : Program 3}

def planned (N p g s shape : Term n) (q : Nat) (d ctx l r pc w xs : Term n)
    (run : Proof Δ (.eq (.app Numeric.execute (pr N (tableAt p) g s (ctl shape q d ctx l r pc w xs)))
      (.app (prepared prep) (pr N (tableAt p) g s (ctl shape q d ctx l r pc w xs)))))
    (eq : Proof Δ (.eq (.app prep (args s g q d ctx w xs)) out)) :
    Proof Δ (.eq (.ternary emit N p (Anchor.packed g s (ctl shape q d ctx l r pc w xs)))
      (.ternary afterCode N (pair (tableAt p) (.unary .succ s)) out)) :=
  (emitEq compiler Numeric.execute N p _).eqTrans (run.eqTrans
    ((prepare _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
      (mapThree afterCode (.refl _) (.refl _) eq)))

end TreeScan.Travel.Multi

end TimeTravelZF.Aux.Replay.Numeric.Internal
