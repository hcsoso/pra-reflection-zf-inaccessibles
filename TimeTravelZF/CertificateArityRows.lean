import TimeTravelZF.CertificateTranslateCases

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Bounds
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)

def pick (q : Program 2) : List (Program 2) → Program 2
  | [] => .zero 2
  | p :: ps => ifZero.apply₃ q p (pick (pred.apply₁ q) ps)

def field := headP.apply₁ Base.current
def leftField := leftCode.apply₁ field
def rightField := rightCode.apply₁ field
def val (p : Program 2) := readTable.apply₃ Base.current (.proj 1) p
def rowStep (ps : List (Program 2)) :=
  ifZero.apply₃ Base.current (.zero 2) (pick (tailP.apply₁ Base.current) ps)
def combine (a b : Program 2) :=
  ifZero.apply₃ a (.zero 2) (ifZero.apply₃ b (.zero 2) (ifLt a b b a))
def both := combine (val leftField) (val rightField)
def termRows := [succ.apply₁ (succ.apply₁ field),
  ifZero.apply₃ field (constNat 2 1) (.zero 2),val field,both,both]
def atomRows := List.replicate 2 (combine (termArity.apply₁ leftField) (termArity.apply₁ rightField))
def formRows := [atomArity.apply₁ field,val field,both,
  ifLt (val field) (constNat 2 2) (val field) (pred.apply₁ (val field))]

theorem terms : termArity = course (rowStep termRows) := rfl
theorem atoms : atomArity = course (rowStep atomRows) := rfl
theorem forms : formulaArity = course (rowStep formRows) := rfl

def pickEq (i : Nat) (ps : List (Program 2)) {q : Program 2} {ρ : Fin 2 → Term n}
    (t : Proof Δ (.eq (.app q ρ) (.numeral i)))
    (h : Proof Δ (.eq (.app (ps.getD i (.zero 2)) ρ) x)) :
    Proof Δ (.eq (.app (pick q ps) ρ) x) := by
  match ps with
  | [] =>
    cases i <;> exact h
  | p :: ps =>
    cases i with
    | zero => exact takeZero q p _ ρ t h
    | succ i =>
      have e := (unaryComp .pred q ρ t).eqTrans (predSucc (.numeral i))
      exact takeSucc q p _ ρ (i := .numeral i) t (pickEq i ps e h)

termination_by ps

def branch (ps : List (Program 2)) (i : Nat) (x : Term n)
    (h : Proof Δ (reads (rowStep ps) (ps.getD i (.zero 2)) (cons (.numeral i) x) y)) :
    Proof Δ (.eq (.unary (course (rowStep ps)) (cons (.numeral i) x)) y) := by
  let s := rowStep ps
  let z := cons (.numeral i) x
  have e := root (Δ := Δ) s z
  exact (Unary.courseEq s z).eqTrans (takeSucc Base.current (.zero 2) _ (atRow s z)
    (e.eqTrans (nodeEq _ _)) (pickEq i ps (MP.left e) h))

def nullEq (ps : List (Program 2)) :
    Proof Δ (.eq (.unary (course (rowStep ps)) .zero) .zero) :=
  (Unary.courseEq _ _).eqTrans (takeZero Base.current (.zero 2) _ _
    (root _ _) (.equation (.zero _)))

def past (ps : List (Program 2)) (q : Program 2) (ρ : Fin 2 → Term n)
    (h : Proof Δ (.eq (.app q ρ) (Nat.repeat (Term.unary .succ) ps.length x))) :
    Proof Δ (.eq (.app (pick q ps) ρ) .zero) := by
  match ps with
  | [] => exact .equation (.zero ρ)
  | p :: ps =>
    change Proof Δ (.eq _ (.unary .succ (Nat.repeat (Term.unary .succ) ps.length x))) at h
    exact takeSucc q p _ ρ h (past ps _ ρ ((unaryComp .pred q ρ h).eqTrans (predSucc _)))

termination_by ps

def overflow (ps : List (Program 2)) (x y : Term n) :
    Proof Δ (.eq (.unary (course (rowStep ps))
      (cons (Nat.repeat (Term.unary .succ) ps.length x) y)) .zero) := by
  let s := rowStep ps
  let z := cons (Nat.repeat (Term.unary .succ) ps.length x) y
  have e := root (Δ := Δ) s z
  exact (Unary.courseEq s z).eqTrans (takeSucc Base.current (.zero 2) _ (atRow s z)
    (e.eqTrans (nodeEq _ _)) (past ps _ _ (MP.left e)))

end TimeTravelZF.Arithmetic.Certificate.Bounds