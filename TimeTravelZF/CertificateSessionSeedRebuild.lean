import TimeTravelZF.CertificateSessionSeedCanonical

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDescent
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
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}

open Descent (normalize give take source depth keyEq bump bumpNext bumpZero)
open TreeScan.Travel (fst pair)
set_option maxHeartbeats 550000


namespace Canonical
open Bounds (rowStep)

def fixed (f : Program 1) : Formula 3 := .eq (.unary f (.var 2)) (.var 2)

def test (f : Program 1) := TreeScan.Travel.Inputs.Test.code (fixed f)

def tests : Tests := ⟨test term,test atom,test form⟩

def args (m d x : Term n) : Fin 3 → Term n := Fin.cases m (Fin.cases d (Fin.cases x Fin.elim0))

def read {f : Program 1} (h : Proof Δ (.eq (.ternary (test f) m d x) .one)) :
    Proof Δ (.eq (.unary f x) x) :=
  by
    have r := (correct (args m d x) (show QuantifierFree (fixed f) from .eq _ _)).take h
    simp only [fixed,Formula.subst,Term.subst_unary,Term.subst] at r
    exact r

def write {f : Program 1} (h : Proof Δ (.eq (.unary f x) x)) :
    Proof Δ (.eq (.ternary (test f) m d x) .one) :=
  by
    apply (correct (args m d x) (show QuantifierFree (fixed f) from .eq _ _)).give
    simp only [fixed,Formula.subst,Term.subst_unary,Term.subst]
    exact h

def laws : tests.Laws where
  variableAt _ := write (leaf _)
  literal e := write (literal e)
  successor _ h := write (next (read h))
  plus _ _ l r := write (Bounds.branch terms 3 _ (children _ 3 (read l) (read r)))
  times _ _ l r := write (Bounds.branch terms 4 _ (children _ 4 (read l) (read r)))
  same _ _ l r := write (Bounds.branch atoms 0 _ (relation _ 0 (read l) (read r)))
  less _ _ l r := write (Bounds.branch atoms 1 _ (relation _ 1 (read l) (read r)))
  atomic _ h := write (atomic (read h))
  negative _ h := write (negative (read h))
  both _ _ l r := write (Bounds.branch forms 2 _ (children _ 2 (read l) (read r)))
  binder _ h := write (binder (read h))

def rebuild (ok : Proof Δ (Uniform.admissible m x)) :
    Proof Δ (.eq (.unary form x) x) :=
  read (laws.accepted x ok)

def closed : Proof (n := 0) [] (Formula.close 2
    (.imp (Uniform.admissible (.var 0) (.var 1)) (.eq (.unary form (.var 1)) (.var 1)))) :=
  Proof.close (.impIntro (rebuild (.logical (.premise .zero))))

end Canonical
end TimeTravelZF.Arithmetic.Certificate.SeedDescent
