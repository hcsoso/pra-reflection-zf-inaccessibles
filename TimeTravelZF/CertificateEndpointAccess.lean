import TimeTravelZF.CertificateJournalFields

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Assembly
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)} {w g a b i h : Term n}

def suffixAt (i g h : Term n) := Formula.eq (.binary Base.drop i g) h

def suffixZero (g : Term n) : Proof Δ (suffixAt .zero g g) := by
  let ys : Fin 1 → Term n := Fin.cases g Fin.elim0
  exact (recBase g (.proj 0) (rhs (.proj 1))).eqTrans
    (.equation (.proj 0 ys))

def suffixNext (d : Proof Δ (suffixAt i g (cons b h))) :
    Proof Δ (suffixAt (.unary .succ i) g h) := by
  let xs : Fin 3 → Term n := Fin.cases i (slots (.binary Base.drop i g) g)
  have e : Proof Δ (.eq (.app (.proj 1) xs) (cons b h)) :=
    (Proof.equation (.proj 1 xs)).eqTrans d
  exact (recStep i g (.proj 0) (rhs (.proj 1))).eqTrans (MP.right e)

def prepend (l : List (Term n)) (g : Term n) := l.foldr cons g

def suffixPrefix {i : Term n} (l : List (Term n)) (d : Proof Δ (suffixAt i g (prepend l h))) :
    Proof Δ (suffixAt (Nat.repeat (Term.unary .succ) l.length i) g h) := by
  match l with
  | [] => exact d
  | a :: l =>
    rw [List.length_cons,← Descent.bumpNext]
    exact suffixPrefix (i := .unary .succ i) l (suffixNext (b := a) (h := prepend l h) d)

def indexCode (w g a i : Term n) := row w g a 0 i

def indexed (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (well w a))
    (d : Proof Δ (suffixAt i g (cons a h))) :
    Proof Δ (checked (indexCode w g a i) w g a) := by
  let s := Base.proofStep
  let xs := atRow s (indexCode w g a i)
  have cell := (binaryComp Base.drop _ _ xs (dataAt s w g a 0 i)
    (ctxAt s w g a 0 i)).eqTrans d
  exact install (j := 0) (by decide) ctx ok
    (expectEq (MP.left cell) (goalAt s w g a 0 i))

def atDepth (w g a : Term n) (l : List (Term n)) :=
  indexCode w (prepend l (cons a g)) a (.numeral l.length)

def underPrefix (l : List (Term n)) (ctx : Proof Δ (envOk w (prepend l (cons a g))))
    (ok : Proof Δ (well w a)) : Proof Δ (checked (atDepth w g a l) w (prepend l (cons a g)) a) := by
  have e : Nat.repeat (Term.unary .succ) l.length (Term.zero : Term n) = .numeral l.length := by
    generalize l.length = j
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg (Term.unary .succ) ih
  have d := suffixPrefix (h := cons a g) l (suffixZero (Δ := Δ) _)
  rw [e] at d
  exact indexed ctx ok d

end TimeTravelZF.Arithmetic.Certificate.Assembly

namespace TimeTravelZF.Arithmetic.Certificate.Uniform
open Program PRLogic PRA Scan Assembly Inaccessible Inaccessible.Induction
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal

def source (k : Nat) : Term 2 := .binary (input k) (.var 0) (.var 1)

def sourceOk (k : Nat) : Proof hypotheses (well width (source k)) := by
  have le : Proof hypotheses (lower width .one) :=
    withinOf ((succAdd .zero (.var 0)).eqTrans (mapOne .succ (zeroAdd _)))
  exact premiseAt (program (Theory.check k)) (program .conclusionAt)
    Target.numerals Target.tuple (fixedSymbol (Theory.check k)) (fixedSymbol .conclusionAt)
    (numeralOk width (.var 1)) (packedOk (.var 0)) le

def sourceRow (k : Nat) :=
  atDepth width .zero (source k) [Assembly.neg conclusion]

def deniedRow (k : Nat) := firstCode width (context k) (Assembly.neg conclusion)

def sourceChecked (k : Nat) :
    Proof hypotheses (checked (sourceRow k) width (assumptions k) (source k)) :=
  underPrefix (g := .zero) [Assembly.neg conclusion] (surrounding k) (sourceOk k)

def deniedChecked (k : Nat) :
    Proof hypotheses (checked (deniedRow k) width (assumptions k) (Assembly.neg conclusion)) :=
  Assembly.premise (checkedContext k) (negOk checkedConclusion)

end TimeTravelZF.Arithmetic.Certificate.Uniform
