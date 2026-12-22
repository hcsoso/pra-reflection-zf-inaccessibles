import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainScopeCourse
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.BodyInduction
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel (fst snd pair)
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b i r m : Term n}
set_option maxHeartbeats 260000
set_option maxRecDepth 6000

variable {P : Program 2}

open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Script.Scan (needLive)

namespace Scope
open Bounds (valid)

variable {d w u v : Term n}
open ValueProgram (graphs)

def schema : Formula 2 := fitsAt (.var 0) (.var 1)
def predicate := Travel.Inputs.Test.code schema
theorem sub (d x : Term n) : schema.subst (slots d x) = fitsAt d x := by
  simp only [schema,fitsAt,nonzeroTerm,Formula.neg,Formula.subst,Term.subst_binary,Term.subst_zero]
  rfl
def give (h : Proof Δ (fitsAt d x)) : Proof Δ (holds predicate d x) := by
  rw [← sub] at h
  exact (correct (slots d x) (A := schema) (.imp (.eq _ _) .falsum)).give h
def take (h : Proof Δ (holds predicate d x)) : Proof Δ (fitsAt d x) := by
  rw [← sub]
  exact (correct (slots d x) (A := schema) (.imp (.eq _ _) .falsum)).take h
def shift (e : Proof Δ (.eq d w)) (h : Proof Δ (holds predicate d x)) : Proof Δ (holds predicate w x) :=
  (mapTwo predicate e.symmEq (.refl _)).eqTrans h

variable {t s : Nat} {ρ : Fin s → Term n}
def combine {p q : Program s} (l : Proof Δ (holds predicate z (.app p ρ)))
    (r : Proof Δ (holds predicate z (.app q ρ))) :
    Proof Δ (holds predicate z (.app (Schema.conjP p q) ρ)) :=
  move (appPair 3 p q ρ) (give (formJoin (take l) (take r)))

def existsAt {p : Program s} (h : Proof Δ (holds predicate (.unary .succ z) (.app p ρ))) :
    Proof Δ (holds predicate z (.app (Schema.exP p) ρ)) :=
  move (appTag 4 p ρ) (give (formExists (take h)))

def cover (k : Nat) (d : Term n) : Clauses.Covers Δ (Nat.repeat (Term.unary .succ) k d) k Term.numeral := by
  match k with
  | 0 => exact fun _ h => False.elim (by omega)
  | k+1 =>
    intro i hi
    cases i with
    | zero => exact incBound (fitOfGap (zeroAdd _))
    | succ i => exact incBound (cover k d i (by omega))

def fixedAtom (j : Nat) (lt : j < 2) (i l : Nat) (hi : i < t) (hl : l < t)
    (h : Clauses.Covers Δ d t Term.numeral) (ρ : Fin s → Term n) :
    Proof Δ (holds predicate d (.app (nodeCode.apply₂ (constNat s j)
      (pairCode.apply₂ (constNat s i) (constNat s l))) ρ)) :=
  move (binaryComp .nodeCode _ _ ρ (constantAt j ρ)
    (binaryComp .pairCode _ _ ρ (constantAt i ρ) (constantAt l ρ)))
      (give (Clauses.atomScope j lt (h i hi) (h l hl)))

def fixed {t : Nat} {d : Term n} (ρ : Fin s → Term n) (A : ZF.Formula) (sc : A.Scoped t)
    (h : Clauses.Covers Δ d t Term.numeral) :
    Proof Δ (holds predicate d (.app (fixedZF s A) ρ)) := by
  match A with
  | .eq i j =>
    have l := (ZF.Formula.scoped_eq _ _ _).mp sc
    exact fixedAtom 0 (by decide) i j l.1 l.2 h ρ
  | .mem i j =>
    have l := (ZF.Formula.scoped_mem _ _ _).mp sc
    exact fixedAtom 1 (by decide) i j l.1 l.2 h ρ
  | .neg A =>
    exact move (appTag 2 _ ρ) (give (liveEq (Script.Scan.negScope _ _).symmEq
      (take (fixed ρ A ((ZF.Formula.scoped_neg _ _).mp sc) h))))
  | .conj A B =>
    have l := (ZF.Formula.scoped_conj _ _ _).mp sc
    exact combine (fixed ρ A l.1 h) (fixed ρ B l.2 h)
  | .ex A =>
    refine existsAt (fixed ρ A ((ZF.Formula.scoped_ex _ _).mp sc) ?_)
    intro i hi
    cases i with
    | zero => exact incBound (fitOfGap (zeroAdd _))
    | succ i => exact incBound (h i (by omega))
termination_by structural A

end Scope
end TimeTravelZF.Arithmetic.Certificate.BodyInduction
