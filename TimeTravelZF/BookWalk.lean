import TimeTravelZF.BookLabel

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Partial
open Source.Quote Library.Encode
variable {w a b c d : Term n} {k : Nat} {xs : Fin k → Term n} {p q : Program k}
namespace Walk
variable {f u v z : Term n} {ys : Fin 3 → Term n} {P Q : Program 3}
/-- In source mode a row carries a pair. In opening mode it carries just its protected term. -/
def op (src : Bool) := if src then closeCode else fillCode
def row (src : Bool) := if src then leftCode.apply₁ Rename.body else Rename.body
def arg := pairCode.apply₂ Rename.depthP (rightCode.apply₁ (.proj 2))
def step (src : Bool) : Program 3 :=
  let test := fun j => ifLt Rename.tag (constNat 3 j)
  let tr := fun t => (op src).apply₂ t arg
  let L := leftCode.apply₁ Rename.body
  let R := rightCode.apply₁ Rename.body
  let same := fun t => Rename.readAt t Rename.remaining
  let both := pairCode.apply₂ (tr L) (tr R)
  nodeCode.apply₂ Rename.tag
    (test 5 (.zero 3) (test 6 (tr (row src)) (test 8 both
      (test 9 (same Rename.body) (test 10 (pairCode.apply₂ (same L) (same R))
        (test 11 (same Rename.body) (Rename.readAt Rename.body (pred.apply₁ Rename.remaining))))))))

def entry (src : Bool) (f r u : Term n) :=
  Term.binary (paramCourse (step src)) (Rename.key f r) u
def inputs (src : Bool) (f r u : Term n) := input (Rename.key f r)
  (.binary (paramTable (step src)) (Rename.key f r) u) u

variable (src : Bool)
def root (f r u : Term n) :
    Proof Δ (.eq (.app Rename.index (inputs src f r u)) (Rename.key f r)) :=
  .equation (.proj 0 _)
def rem (f r u : Term n) :
    Proof Δ (.eq (.app Rename.remaining (inputs src f r u)) r) :=
  (unaryComp .rightCode _ _ (root src f r u)).eqTrans (pairFields.right _ _)
def original (f r u : Term n) :
    Proof Δ (.eq (.app Rename.original (inputs src f r u)) f) :=
  (unaryComp .leftCode _ _ (root src f r u)).eqTrans (pairFields.left _ _)
def head (i : Nat) (a r u : Term n) :
    Proof Δ (.eq (.app Rename.tag (inputs src (tagTerm i a) r u)) (.numeral i)) :=
  (firstEq (original src _ r u)).eqTrans (headEq _ _)
def data (i : Nat) (a r u : Term n) :
    Proof Δ (.eq (.app Rename.body (inputs src (tagTerm i a) r u)) a) :=
  (moreEq (original src _ r u)).eqTrans (tailEq _ _)

def read {src : Bool} (hp : Proof Δ (.eq (.app P (inputs src f r u)) a))
    (hq : Proof Δ (.eq (.app Q (inputs src f r u)) b))
    (lt : Proof Δ (Internal.lower (Rename.key f r) (.unary .succ (Rename.key a b)))) :
    Proof Δ (.eq (.app (Rename.readAt P Q) (inputs src f r u)) (entry src a b u)) := by
  let ts := inputs src f r u
  exact (ternaryComp .readTable _ (.proj 1) _ ts (root src f r u) (.equation (.proj 1 ts))
    (binaryComp .pairCode _ _ ts hp hq)).eqTrans (paramRead (step src) u lt)

def before (i j : Nat) {B : Program 3} (C : Program 3)
    (t : Proof Δ (.eq (.app P ys) (.numeral i))) (h : Proof Δ (.eq (.app B ys) x)) :
    Proof Δ (.eq (.app (ifLt P (constNat 3 (i+(j+1))) B C) ys) x) := by
  have pos := (binaryComp .sub _ _ ys (numeralEquation ys (i+(j+1))) t).eqTrans
    ((mapTwo .sub (numeralSum i (j+1)).symmEq (.refl _)).eqTrans (cancelFirst _ _))
  exact takeSucc _ _ _ ys (i := .numeral j) pos h

def argument (f r u : Term n) :
    Proof Δ (.eq (.app arg (inputs src f r u))
      (.binary .pairCode (Rename.depth u r) (.unary .rightCode u))) := by
  let ts := inputs src f r u
  have e : Proof Δ (.eq (.app (.proj 2) ts) u) := .equation (.proj 2 ts)
  exact binaryComp .pairCode _ _ ts
    (binaryComp .sub _ _ ts (unaryComp .leftCode _ ts e) (rem src f r u))
    (unaryComp .rightCode _ ts e)
end Walk
end Partial
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
