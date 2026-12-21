import TimeTravelZF.CertificateLookupSelect

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode.Route.Introduction
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row pairMove)
open TreeScan.Travel (drop)
open Script.Scan (nonzeroTerm)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n : Nat} {Δ : List (Formula n)} {w g a b c t x y p l d e r : Term n}
variable {f : Program 1}
set_option maxHeartbeats 2000000


open Plan (catalogue initialSeed)
open TreeScan.Travel.Grid (dropSize)


def partition (h : Proof Δ (.eq (drop d l) (cons x y))) :
    Proof Δ (.eq (.unary Lists.size l)
      (.binary .add d (.unary Lists.size (cons x y)))) := by
  have z := dropSize (Δ := Δ) l d
  have live := z.symmEq.eqTrans ((mapOne Lists.size h).eqTrans (sizeCons x y))
  have lt := TreeScan.bigger (Script.Scan.liveEq live.symmEq (.succNotZero _))
  have le := withinOf ((addSucc d (.binary .sub (.unary Lists.size l) (.unary .succ d))).eqTrans
    ((succAdd _ _).symmEq.eqTrans lt))
  exact le.symmEq.eqTrans (mapTwo .add (.refl d) (z.symmEq.eqTrans (mapOne Lists.size h)))

/-- The counter projection of a plan is independent of the language,
branch evaluator and surrounding context. Only the seed projection is used. -/
def counter (f : Program 1) : Plan :=
  ⟨Inaccessible.Induction.language 0,false,f,.proj 0,.proj 0,.proj 0,.proj 0,.proj 0⟩

def numbering (f : Program 1) (h : Proof Δ (.eq (drop d (catalogue a)) (cons x y))) :
    Proof Δ (.eq (index (.binary (fold keyCode f) y (initialSeed a)))
      (.binary .add (.numeral 10) d)) := by
  let P := counter f
  let σ : Fin 1 → Term n := Fin.cases (initialSeed a) Fin.elim0
  have eq : Proof Δ (.eq (P.seed (initialSeed a)) (initialSeed a)) := .equation (.proj 0 σ)
  have s : Proof Δ (P.starts (cons x y) (.binary .add (.numeral 10) d) (initialSeed a)) :=
    eq.eqTrans ((mapTwo .add (.refl _) (partition h)).eqTrans (addAssoc _ _ _).symmEq)
  exact (mapOne .pred (mapOne tailP (mapTwo (fold keyCode f) (.refl y) eq.symmEq))).eqTrans
    (P.position s)

end TimeTravelZF.Arithmetic.Certificate.AnswerCode.Route.Introduction
