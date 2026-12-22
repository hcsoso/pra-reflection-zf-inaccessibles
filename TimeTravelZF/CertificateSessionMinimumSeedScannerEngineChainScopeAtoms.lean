import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainScopeTerms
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

open Translation (split)
def atomSplit (z : Term n) (j : Nat) (x y : Term n)
    (leaf : Proof Δ (holds predicate (next3 z) (cons (.numeral j) (Travel.pair .one .zero))))
    (ar : Proof Δ (.eq (.unary atomArity (split (.numeral j) x y))
      (joinValue (.unary termArity x) (.unary termArity y))))
    (ok : Proof Δ (Bounds.inAtom z (split (.numeral j) x y))) :
    Proof Δ (holds predicate (.unary .succ z) (.unary atomP (split (.numeral j) x y))) := by
  let ρ : Fin 1 → Term n := Fin.cases (split (.numeral j) x y) Fin.elim0
  have live := Bounds.splitAt ar ok
  have l := Values.valid live.conjLeft
  have r := Values.valid live.conjRight
  have e : Proof Δ (.eq (.app pred ρ) (Travel.pair (.numeral j) (Travel.pair x y))) :=
    (mapOne .pred (nodeEq _ _)).eqTrans (predSucc _)
  have tag := (unaryComp .leftCode _ _ e).eqTrans (pairFields.left _ _)
  have p := (unaryComp .rightCode _ _ e).eqTrans (pairFields.right _ _)
  have el := (unaryComp .leftCode _ _ p).eqTrans (pairFields.left _ _)
  have er := (unaryComp .rightCode _ _ p).eqTrans (pairFields.right _ _)
  have L := move (unaryComp .rightCode _ _ (unaryComp valuePair _ _ el)) l.conjRight
  have R := move (unaryComp .leftCode _ _ (unaryComp valuePair _ _ er)) r.conjLeft
  have test := move (binaryComp .nodeCode _ _ ρ tag (binaryComp .pairCode _ _ ρ
    (constantAt 1 _) (constantAt 0 _))) leaf
  exact existsAt (existsAt (combine L (combine R test)))

def atomNode (z t x y : Term n)
    (h : Proof Δ (Bounds.inAtom z (split t x y))) :
    Proof Δ (holds predicate (.unary .succ z) (.unary atomP (split t x y))) := by
  let p := Term.unary .pred t
  refine casesOf (zeroCases t) ?_ ?_
  · have e : Proof (.eq t .zero :: Δ) (.eq t .zero) := assumeEq
    have v := mapTwo .nodeCode e (.refl (Travel.pair x y))
    exact move (mapOne atomP v) (atomSplit z 0 x y (give (Clauses.atomScope 0 (by decide) (cover 3 z 1 (by decide)) (cover 3 z 0 (by decide)))) (Bounds.sameArity _ _)
      (Bounds.transport (mapOne atomArity v) (PRA.under _ h)))
  · let E := Formula.eq t (.unary .succ p)
    have e : Proof (E :: Δ) E := .logical (.premise .zero)
    refine casesOf (zeroCases p) ?_ ?_
    · have q : Proof (.eq p .zero :: E :: Δ) (.eq p .zero) := assumeEq
      have v := mapTwo .nodeCode ((PRA.under _ e).eqTrans (mapOne .succ q))
        (.refl (Travel.pair x y))
      exact move (mapOne atomP v) (atomSplit z 1 x y (give (Clauses.atomScope 1 (by decide) (cover 3 z 1 (by decide)) (cover 3 z 0 (by decide)))) (Bounds.lessArity _ _)
        (Bounds.transport (mapOne atomArity v) (PRA.under _ (PRA.under _ h))))
    · let F := Formula.eq p (.unary .succ (.unary .pred p))
      have q : Proof (F :: E :: Δ) F := .logical (.premise .zero)
      have v := mapTwo .nodeCode ((PRA.under _ e).eqTrans (mapOne .succ q))
        (.refl (Travel.pair x y))
      exact .absurd ((PRA.under F (PRA.under E (needLive h))).impElim ((mapOne atomArity v).eqTrans
        (Bounds.overflow Bounds.atomRows (.unary .pred p) (Travel.pair x y))))

def atom (z : Term n) (h : Proof Δ (Bounds.inAtom z x)) :
    Proof Δ (holds predicate (.unary .succ z) (.unary atomP x)) := by
  have nz : Proof Δ (nonzeroTerm x) :=
    .impIntro (.impElim (PRA.under _ (needLive h)) ((mapOne atomArity assumeEq).eqTrans
      (Bounds.nullEq Bounds.atomRows)))
  have e := (PairRange.nonempty nz).symmEq.eqTrans (mapTwo .nodeCode (.refl _)
    (PairRange.allPairs _).symmEq)
  exact move (mapOne atomP e) (atomNode z _ _ _ (Bounds.transport (mapOne atomArity e) h))

end Scope
end TimeTravelZF.Arithmetic.Certificate.BodyInduction
