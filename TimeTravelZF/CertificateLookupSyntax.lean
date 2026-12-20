import TimeTravelZF.CertificateListInduction

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
variable {n : Nat} {Δ : List (Formula n)} {w a b x y p i : Term n}

variable {f : Program 1}
def Safe (f : Program 1) := ∀ {m : Nat} {Γ : List (Formula m)} (w x : Term m),
  Proof Γ (well (.unary .succ w) (.unary f x))

def head (u : Term n) := Term.unary tailP u
def rest (u : Term n) := Term.unary headP u
def index (u : Term n) := Term.unary .pred (head u)
def selected (f : Program 1) (x : Term n) :=
  Term.ternary .ifZero (head x) (.unary f (rest x)) bottom
def line (f : Program 1) (x u : Term n) :=
  arrow (Assembly.neg (Assembly.conj
    (equals (.numeral keyCode) (.unary Target.numerals (index u))) (selected f x))) (rest u)

def selectOk (safe : Safe f) (w x : Term n) :
    Proof Δ (well (.unary .succ w) (selected f x)) := by
  refine casesOf (zeroCases (head x)) ?_ ?_
  · exact Translation.moveWell ((mapThree .ifZero (.logical (.premise .zero))
      (.refl _) (.refl _)).eqTrans (zeroBranch _ _)) (safe w _)
  · exact Translation.moveWell ((mapThree .ifZero (.logical (.premise .zero))
      (.refl _) (.refl _)).eqTrans (succBranch _ _ _)) (bottomOk _)

def lineOk (safe : Safe f) (x : Term n) (h : Proof Δ (well (.unary .succ w) (rest y))) :
    Proof Δ (well (.unary .succ w) (line f x y)) :=
  arrowOk (negOk (andOk (equalsOk (keyOk w) (numeralOk _ _)) (selectOk safe w x))) h

variable {ρ : Fin 3 → Term n} {s t : Program 3}
def binaryAt (j : Nat) (u : Proof Δ (.eq (.app s ρ) x)) (v : Proof Δ (.eq (.app t ρ) y)) :
    Proof Δ (.eq (.app (binaryP j s t) ρ) (cons (.numeral j) (cons x y))) :=
  pairAt (constantAt j ρ) (pairAt u v)

def cellProof (f : Program 1) (x u p : Term n) :
    Proof Δ (.eq (.ternary (cell keyCode f) x u p) (cons (index u) (line f x u))) := by
  let xs : Fin 3 → Term n := Fin.cases x (Fin.cases u (Fin.cases p Fin.elim0))
  have i : Proof Δ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  have j : Proof Δ (.eq (.app (.proj 1) xs) u) := .equation (.proj 1 xs)
  have z := (constantAt (Δ := Δ) (node 0 0) xs).eqTrans (nodeNumeral 0 0)
  have count := unaryComp .pred _ xs (unaryComp tailP _ xs j)
  have sel := ternaryComp .ifZero _ _ _ xs (unaryComp tailP _ xs i)
    (unaryComp f _ xs (unaryComp headP _ xs i)) z
  have key := binaryAt 1 (constantAt keyCode xs) (unaryComp Target.numerals _ xs count)
  exact pairAt count (binaryAt 3 (binaryAt 3 (binaryAt 2 key sel) z) (unaryComp headP _ xs j))

def result (f : Program 1) (x p : Term n) := rest (.binary (fold keyCode f) x p)
def nilEq (f : Program 1) (p : Term n) :
    Proof Δ (.eq (result f .zero p) bottom) := by
  let xs : Fin 1 → Term n := Fin.cases p Fin.elim0
  have i : Proof Δ (.eq (.app (.proj 0) xs) p) := .equation (.proj 0 xs)
  have z := (constantAt (Δ := Δ) (node 0 0) xs).eqTrans (nodeNumeral 0 0)
  exact (mapOne headP ((foldNil nilP (cell keyCode f) p).eqTrans (pairAt i z))).eqTrans
    (pairFields.headNode _ _)

def consEq (f : Program 1) (x y p : Term n) :
    Proof Δ (.eq (result f (cons x y) p) (line f x (.binary (fold keyCode f) y p))) :=
  (mapOne headP ((foldCons nilP (cell keyCode f) x y p).eqTrans (cellProof f x _ p))).eqTrans
    (pairFields.headNode _ _)

end TimeTravelZF.Arithmetic.Certificate.AnswerCode