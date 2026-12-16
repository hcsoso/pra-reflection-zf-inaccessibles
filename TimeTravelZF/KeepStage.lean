import TimeTravelZF.KeepRoute
import TimeTravelZF.ReplaceComplete

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Reindex
open Script.Scan Anchor Lowering Exit
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f : Term n}

def compiler := Source.compileWith Source.sourceBuilder
def root (p : Term n) := Term.unary compiler p
def tableAt (p : Term n) := compiledTable compiler p
def extra := withDraws (withReturns (withRegular (withMinimum triggerStarts)))
def emit := emitTree compiler Numeric.execute
def boot := bootTree compiler
def stage (N p i : Term n) := stageTerm boot emit i N p
def onTape (N p i g s c : Term n) :=
  Formula.conj (.eq (stage N p i) (Anchor.packed g s c))
    (.conj (valid N g s) (Internal.lower (size g) i))

def emptyFrame : Term n := Env.packed .zero .zero .zero (pair .zero .zero)
def first (p : Term n) := child (root p) .zero emptyFrame .zero

def bootEq (N p : Term n) : Proof Δ (.eq (.binary boot N p) (first p)) := by
  let ys : Fin 2 → Term n := Fin.cases N (Fin.cases p Fin.elim0)
  have q : Proof Δ (.eq (.app (.proj 1) ys) p) := .equation (.proj 1 ys)
  have z := numeralEquation (Δ := Δ) ys 0
  have fr := binaryComp .pairCode _ _ ys z (binaryComp .pairCode _ _ ys z
    (binaryComp .pairCode _ _ ys z (binaryComp .pairCode _ _ ys z z)))
  exact binaryComp .pairCode _ _ ys (binaryComp .nodeCode _ _ ys (unaryComp compiler _ ys q) z)
    (binaryComp .pairCode _ _ ys fr z)

def zeroStage (N p : Term n) : Proof Δ (onTape N p .zero .zero (initial N) (first p)) := by
  let ys : Fin 2 → Term n := Fin.cases N (Fin.cases p Fin.elim0)
  have hn : Proof Δ (.eq (.app (.proj 0) ys) N) := .equation (.proj 0 ys)
  have init := binaryComp .pairCode (.zero 2) _ ys (.equation (.zero ys))
    (binaryComp .pairCode _ boot ys (unaryComp .succ _ ys (unaryComp seedCode _ ys hn)) (bootEq N p))
  exact .conjIntro ((initialEquation boot emit N p).eqTrans init)
    (.conjIntro (beginRun N) (replaceBound sizeNil.symmEq (.refl _) (withinSelf .zero)))

def checkedStart (N : Term n) (ok : Proof Δ (.eq (.unary refuteZF p) .one)) :
    Proof Δ (.conj (provesAt Replace.scanner (root p) .zero)
      (onTape N p .zero .zero (initial N) (first p))) :=
  .conjIntro (Replace.refutation p ok) (zeroStage N p)

def liveControl (shape : Term n) (op : Nat) (body ctx l r pc w xs : Term n) :
    Proof Δ (nonzeroTerm (fst (ctl shape op body ctx l r pc w xs))) :=
  liveEq ((pairFields.left _ _).eqTrans (nodeEq _ _)).symmEq (.succNotZero _)

def progress {q : Nat} (state : Proof Δ (onTape N p i g s c))
    (lt : q < 10) (live : Proof Δ (nonzeroTerm (fst c)))
    (code : Proof Δ (.eq (.unary opcode c) (.numeral q)))
    (out : Proof Δ (.conj (.eq (Exit.advance N (tableAt p) (Anchor.packed g s c))
      (Anchor.packed (push m g) t d)) (valid N (push m g) t))) :
    Proof Δ (onTape N p (.unary .succ i) (push m g) t d) := by
  have next := (successorEquation (Δ := Δ) boot emit i N p).eqTrans
    (mapThree (Numeric.advance emit) (.refl _) (.refl _) (Proof.conjLeft state))
  have eq := logicEq compiler extra N p g s lt live code
  have len := incBound (Proof.conjRight (Proof.conjRight state))
  exact .conjIntro (next.eqTrans (eq.eqTrans (.conjLeft out)))
    (.conjIntro (.conjRight out) (replaceBound (sizeCons _ _).symmEq (.refl _) len))

end TreeScan.Travel.Reindex

end TimeTravelZF.Aux.Replay.Numeric.Internal
