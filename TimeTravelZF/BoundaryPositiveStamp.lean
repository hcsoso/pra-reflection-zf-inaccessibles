import TimeTravelZF.BoundaryPositiveDraw
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

variable {f e : Term n}

def record (N p w i f : Term n) :=
  pair i (pair f (pair (.unary Lists.size p) (pair N (indices w))))
def tag (i f e : Term n) := pair i (pair f e)
def marks (k : Nat) (N p b c u : Term n) :=
  Term.ternary (Machine.markCode k) N (pair p b) (pair c u)
def controls (b : Term n) := snd (snd (snd b))
def marked (k : Nat) (N p b c u : Term n) :=
  cat (fst (snd (snd b))) (marks k N p b c u)

def fresh (k : Nat) (N p b c i f e : Term n) :
    Proof Δ (.eq (.ternary (Machine.freshCode k) N (pair p b) (pair c (tag i f e)))
      (record N p (width k b) i f)) := by
  let ys := input N (pair p b) (pair c (tag i f e))
  have st : Proof Δ (.eq (.app (.proj 1) ys) (pair p b)) := .equation (.proj 1 ys)
  have spec : Proof Δ (.eq (.app Machine.arg ys) (pair c (tag i f e))) := .equation (.proj 2 ys)
  have w := unaryComp (Machine.width k) _ ys (Target.right st)
  have credit := binaryComp .pairCode (.proj 0) _ ys (.equation (.proj 0 ys))
    (unaryComp Lists.indices _ ys w)
  have ticket := binaryComp .pairCode _ _ ys (unaryComp Lists.size _ ys (Target.left st)) credit
  exact binaryComp .pairCode _ _ ys (Target.left (Target.right spec))
    (binaryComp .pairCode _ _ ys (Target.left (Target.right (Target.right spec))) ticket)

def grow (k : Nat) (N p b c i f e : Term n) :
    Proof Δ (.eq (enlarged k N p b c (tag i f e))
      (Target.body (savedPage (fst b) (record N p (width k b) i f)) (fst (snd b))
        (marked k N p b c (tag i f e)) (controls b))) := by
  let ys := input N (pair p b) (pair c (tag i f e))
  have st : Proof Δ (.eq (.app (.proj 1) ys) (pair p b)) := .equation (.proj 1 ys)
  have cur := Target.right st
  have tail := unaryComp .rightCode _ ys cur
  have rest := unaryComp .rightCode _ ys tail
  have ds := binaryComp Lists.append _ _ ys (unaryComp .leftCode _ ys cur)
    (binaryComp .nodeCode (Machine.freshCode k) _ ys (fresh _ _ _ _ _ _ _ _) (numeralEquation ys 0))
  have ms := binaryComp Lists.append _ (Machine.markCode k) ys (unaryComp .leftCode _ ys rest) (.refl _)
  exact binaryComp .pairCode _ _ ys ds (binaryComp .pairCode _ _ ys (unaryComp .leftCode _ ys tail)
    (binaryComp .pairCode _ _ ys ms (unaryComp .rightCode _ ys rest)))

def closed (k : Nat) (N p b c u : Term n) :=
  closedGraph k (enlarged k N p b c u) (glue N p b c u) (arrows N p b c u)

def afterEq (k : Nat) (N p b c i f e : Term n) :
    Proof Δ (.eq (afterBirth k N p b c (tag i f e))
      (Target.body (savedPage (fst b) (record N p (width k b) i f)) (closed k N p b c (tag i f e))
        (marked k N p b c (tag i f e)) (controls b))) := by
  let u := tag i f e
  let ys := input (enlarged k N p b c u) (glue N p b c u) (arrows N p b c u)
  exact (binaryComp Machine.replaceGraph (.proj 0) (Machine.closeGraph k) ys
    ((Proof.equation (.proj 0 ys)).eqTrans (grow _ _ _ _ _ _ _ _)) (.refl _)).eqTrans
    (Target.replace _ _ _ _)

def appendEq (k : Nat) (N p b c i f e : Term n) :
    Proof Δ (.eq (fst (enlarged k N p b c (tag i f e)))
      (savedPage (fst b) (record N p (width k b) i f))) :=
  (mapOne .leftCode (grow _ _ _ _ _ _ _ _)).eqTrans (pairFields.left _ _)

def newWidth (k : Nat) (N p b c i f e : Term n) :
    Proof Δ (.eq (width k (enlarged k N p b c (tag i f e))) (.unary .succ (width k b))) :=
  (widthEq _ _).eqTrans ((mapTwo .add (.refl _) ((mapOne Lists.size (appendEq _ _ _ _ _ _ _ _)).eqTrans
    (Target.appendSize _ _))).eqTrans ((addSucc _ _).eqTrans (mapOne .succ (widthEq _ _).symmEq)))

def sameDots (k : Nat) (N p b c i f e : Term n) :
    Proof Δ (.eq (fst (afterBirth k N p b c (tag i f e))) (fst (enlarged k N p b c (tag i f e)))) :=
  (mapOne .leftCode (afterEq _ _ _ _ _ _ _ _)).eqTrans
    ((pairFields.left _ _).eqTrans (appendEq _ _ _ _ _ _ _ _).symmEq)

def widthAfter (k : Nat) (N p b c i f e : Term n) :
    Proof Δ (.eq (width k (afterBirth k N p b c (tag i f e))) (.unary .succ (width k b))) :=
  (widthEq _ _).eqTrans ((mapTwo .add (.refl _) (mapOne Lists.size
    (sameDots _ _ _ _ _ _ _ _))).eqTrans ((widthEq _ _).symmEq.eqTrans (newWidth _ _ _ _ _ _ _ _)))
end TimeTravelZF.Inaccessible.Deduction.Permanent
