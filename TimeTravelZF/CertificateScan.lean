import TimeTravelZF.CertificateBind
import TimeTravelZF.ChildRead

/-! The empty-context universal rule of the numerical U checker. Each
table entry is zero for rejection, or a sequent code. A successful child
must have positive width and empty context before removing a binder. -/

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Scan
open PRLogic PRA Program Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)} {w a p : Term n}

def output (w a : Term n) := Term.binary .nodeCode w (.binary .nodeCode .zero a)
def promotion : Program 1 :=
  let ctx := tailP.apply₁ headP
  let body := headP.apply₁ headP
  let next := nodeCode.apply₂ (pred.apply₁ tailP)
    (nodeCode.apply₂ (.zero 1) (nodeCode.apply₂ (constNat 1 4) body))
  ifZero.apply₃ tailP (.zero 1) (ifZero.apply₃ ctx next (.zero 1))

def promote (w a : Term n) : Proof Δ (.eq (.unary promotion (output (.unary .succ w) a))
    (output w (bind a))) := by
  let y := Term.binary .nodeCode (.zero : Term n) a
  let xs : Fin 1 → Term n := Fin.cases (output (.unary .succ w) a) Fin.elim0
  have width : Proof Δ (.eq (.app tailP xs) (.unary .succ w)) := pairFields.tailNode _ _
  have data : Proof Δ (.eq (.app headP xs) y) := pairFields.headNode _ _
  have ctx := (unaryComp tailP headP xs data).eqTrans (pairFields.tailNode _ _)
  have body := (unaryComp headP headP xs data).eqTrans (pairFields.headNode _ _)
  have dec := (unaryComp .pred tailP xs width).eqTrans (predSucc w)
  unfold promotion
  refine takeSucc _ _ _ xs width (takeZero _ _ _ xs ctx ?_)
  exact binaryComp .nodeCode _ _ xs dec (binaryComp .nodeCode _ _ xs (.equation (.zero xs))
    (binaryComp .nodeCode _ _ xs (constantAt 4 xs) body))

def tag := gate (tailP.apply₁ (.proj 0)) (constNat 2 4) (constNat 2 1)
def child : Program 2 := readTable.apply₃ (.proj 0) (.proj 1) (headP.apply₁ (.proj 0))
def step (core : Program 2) := ifZero.apply₃ tag core (promotion.apply₁ child)
def read (core : Program 2) (p : Term n) := Term.unary (course (step core)) p

variable (core : Program 2)
def extend (h : Proof Δ (.eq (read core p) (output (.unary .succ w) a))) :
    Proof Δ (.eq (read core (bind p)) (output w (bind a))) := by
  let x := bind p
  let t := Term.unary (table (step core)) x
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases t Fin.elim0)
  have i : Proof Δ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  have j : Proof Δ (.eq (.app (.proj 1) xs) t) := .equation (.proj 1 xs)
  have key := (unaryComp tailP _ xs i).eqTrans (pairFields.tailNode _ _)
  have arg := (unaryComp headP _ xs i).eqTrans (pairFields.headNode _ _)
  have hit : Proof Δ (.eq (.app tag xs) .one) :=
    gateIntro key (constantAt 4 xs) (.refl _) (constantAt 1 xs)
  have old : Proof Δ (.eq (.app child xs) (output (.unary .succ w) a)) :=
    (ternaryComp .readTable _ _ _ xs i j arg).eqTrans
      ((TreeScan.readBelow (step core) (nodeRightGap _ _)).eqTrans h)
  exact (Unary.courseEq (step core) x).eqTrans
    (takeSucc tag core (promotion.apply₁ child) xs hit
      ((unaryComp promotion child xs old).eqTrans (promote w a)))

def result := (course (step core)).apply₁ (.proj 2 : Program 3)
def target : Program 3 := nodeCode.apply₂ (.proj 0) (nodeCode.apply₂ (.zero 3) (.proj 1))
def check := gate (result core) target (constNat 3 1)
def inputs (w a p : Term n) : Fin 3 → Term n :=
  Fin.cases w (Fin.cases a (Fin.cases p Fin.elim0))

def resultEq (w a p : Term n) :
    Proof Δ (.eq (.app (result core) (inputs w a p)) (read core p)) :=
  unaryComp _ _ _ (.equation (.proj 2 (inputs w a p)))

def targetEq (w a p : Term n) :
    Proof Δ (.eq (.app target (inputs w a p)) (output w a)) :=
  binaryComp .nodeCode _ _ _ (.equation (.proj 0 (inputs w a p)))
    (binaryComp .nodeCode _ _ _ (.equation (.zero _)) (.equation (.proj 1 (inputs w a p))))

def accept (h : Proof Δ (.eq (read core p) (output w a))) :
    Proof Δ (Generalize.valid (check core) w a p) :=
  gateIntro (resultEq core w a p) (targetEq w a p) h (constantAt 1 _)

def recover (h : Proof Δ (Generalize.valid (check core) w a p)) :
    Proof Δ (.eq (read core p) (output w a)) :=
  .conjLeft (gateElim (c := constNat 3 1) (resultEq core w a p) (targetEq w a p) h)

def rule : Generalize.Rule (check core) :=
  fun _ _ _ h => accept core (extend core (recover core h))

def universalClosure : Proof [] (Formula.close 3
    (.imp (Generalize.valid (check core) (.var 0) (.var 1) (.var 2))
      (Generalize.valid (check core) .zero (wrapped (.var 0) (.var 1)) (wrapped (.var 0) (.var 2))))) :=
  Generalize.closed _ (rule core)

end TimeTravelZF.Arithmetic.Certificate.Scan