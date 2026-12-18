import TimeTravelZF.BoundaryPermanentGraph
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

def roof (i : Term n) := cell .zero i
def insert (i : Term n) := cell .one i
def roofLabel (k : Nat) (b i : Term n) :=
  pair i (pair .one (.binary (Machine.upperEdges k) b i))
def insertLabel (k : Nat) (b i : Term n) :=
  pair (level k b i) (pair .zero (.binary (Machine.insertEdges k) b i))

def roofProposal (b : Term n) (hi : Proof Δ (Internal.lower (.numeral k) i)) :
    Proof Δ (.eq (.binary (Machine.roofPlan k) b i) (.unary .succ (roofLabel k b i))) := by
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases i Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 1) ys) i) := .equation (.proj 1 ys)
  have no := (binaryComp .sub _ _ ys idx (numeralEquation ys k)).eqTrans
    ((mapTwo .sub (.refl _) hi.symmEq).eqTrans (subBound _ _))
  exact takeZero _ _ _ ys no (unaryComp .succ _ ys (binaryComp .pairCode _ _ ys idx
    (binaryComp .pairCode _ (Machine.upperEdges k) ys (numeralEquation ys 1) (.refl _))))

def insertProposal (hi : Proof Δ (Internal.lower (width k b) (.unary .succ i))) :
    Proof Δ (.eq (.binary (Machine.basePlan k) b i) (.unary .succ (insertLabel k b i))) := by
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases i Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 1) ys) i) := .equation (.proj 1 ys)
  have w := unaryComp (Δ := Δ) (Machine.width k) (.proj 0) ys (.equation (.proj 0 ys))
  exact less idx w hi (unaryComp .succ _ ys (binaryComp .pairCode (Machine.level k) _ ys (.refl _)
    (binaryComp .pairCode _ (Machine.insertEdges k) ys (numeralEquation ys 0) (.refl _))))

def roofPlan (b : Term n) (hi : Proof Δ (Internal.lower (.numeral k) i)) :
    Proof Δ (.eq (.binary (Machine.plan k) b (roof i)) (.unary .succ (roofLabel k b i))) := by
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases (roof i) Fin.elim0)
  have pos := (Proof.equation (Δ := Δ) (.proj 1 ys)).eqTrans (nodeEq .zero i)
  have raw := (unaryComp .pred _ ys pos).eqTrans (predSucc _)
  have step := (binaryComp (Machine.roofPlan k) (.proj 0) _ ys (.equation (.proj 0 ys))
    (Target.right raw)).eqTrans (roofProposal b hi)
  exact takeSucc _ _ _ ys pos (takeZero _ _ _ ys (Target.left raw) step)

def insertPlan (hi : Proof Δ (Internal.lower (width k b) (.unary .succ i))) :
    Proof Δ (.eq (.binary (Machine.plan k) b (insert i)) (.unary .succ (insertLabel k b i))) := by
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases (insert i) Fin.elim0)
  have pos := (Proof.equation (Δ := Δ) (.proj 1 ys)).eqTrans (nodeEq .one i)
  have raw := (unaryComp .pred _ ys pos).eqTrans (predSucc _)
  have tag := Target.left raw
  have step := (binaryComp (Machine.basePlan k) (.proj 0) _ ys (.equation (.proj 0 ys))
    (Target.right raw)).eqTrans (insertProposal hi)
  exact takeSucc _ _ _ ys pos (takeSucc _ _ _ ys (i := .zero) tag (Orient.selectYes tag step))

def enlarged (k : Nat) (N p b c u : Term n) :=
  Term.ternary (Machine.enlargeCode k) N (pair p b) (pair c u)
def glue (N p b c u : Term n) :=
  fst (.ternary Machine.graph N (pair p b) (pair c u))
def arrows (N p b c u : Term n) :=
  Term.ternary Machine.extras N (pair p b) (pair c u)
def afterBirth (k : Nat) (N p b c u : Term n) :=
  Term.ternary (Machine.closeBoard k) (enlarged k N p b c u)
    (glue N p b c u) (arrows N p b c u)

def commit (N p c : Term n) (plan : Proof Δ (.eq (.binary (Machine.plan k) b i) (.unary .succ u))) :
    Proof Δ (.eq (.ternary (Machine.birthCode k) N (pair p b) (pair c i))
      (.unary .succ (pair (savedPage p b) (afterBirth k N p b c u)))) := by
  let ys := input N (pair p b) (pair c u)
  have st : Proof Δ (.eq (.app (.proj 1) ys) (pair p b)) := .equation (.proj 1 ys)
  have page := binaryComp Lists.append _ _ ys (Target.left st)
    (binaryComp .nodeCode _ _ ys (Target.right st) (numeralEquation ys 0))
  have eq := unaryComp (Δ := Δ) .leftCode Machine.graph ys (.refl _)
  have out := binaryComp .pairCode _ _ ys page (ternaryComp (Machine.closeBoard k)
    (Machine.enlargeCode k) _ Machine.extras ys (.refl _) eq (.refl _))
  exact (Target.execute (Machine.plan k) (Machine.commitCode k) _ _ _ _ _ _ plan).eqTrans
    (mapOne .succ out)
end TimeTravelZF.Inaccessible.Deduction.Permanent
