import TimeTravelZF.CertificateSessionMinimumBodyReads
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

def both (P : Program 2) (z a : Term n) :=
  Formula.conj (holds P z (fst a)) (holds P z (snd a))
def bothTemplate (P : Program 2) := both P (.var (n := 2) 0) (.var 1)
def pairTest (P : Program 2) := Travel.Inputs.Test.code (bothTemplate P)
theorem bothPlain (P : Program 2) : QuantifierFree (bothTemplate P) := by
  exact .conj (.eq _ _) (.eq _ _)
theorem bothEq (P : Program 2) (z a : Term n) :
    (bothTemplate P).subst (slots z a) = both P z a := by
  simp only [bothTemplate,both,holds,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_one,fst,snd,Term.subst,slots,Fin.cases_zero]
  rfl
def pack (h : Proof Δ (both P z a)) : Proof Δ (holds (pairTest P) z a) := by
  rw [← bothEq] at h
  exact (correct (slots z a) (bothPlain P)).give h
def unpack (h : Proof Δ (holds (pairTest P) z a)) : Proof Δ (both P z a) := by
  rw [← bothEq]
  exact (correct (slots z a) (bothPlain P)).take h

open ValueProgram (graphs)
def termStep := ValueProgram.step graphs
def doubleP : Program 1 := add.apply₂ (.proj 0) (.proj 0)
def terms (P : Program 2) : Spec := ⟨termArity,doubleP,termStep,pairTest P⟩
def doubleEq (x : Term n) : Proof Δ (.eq (.unary doubleP x) (twice x)) := by
  let ρ : Fin 1 → Term n := Fin.cases x Fin.elim0
  have e : Proof Δ (.eq (.app (.proj 0) ρ) x) := .equation (.proj 0 ρ)
  exact binaryComp .add _ _ ρ e e

namespace Value
open Rename (body remaining readAt)
def twoLess := sub.apply₂ remaining (constNat 3 2)
def child := leftCode.apply₁ (readAt body (pred.apply₁ remaining))
def left := rightCode.apply₁ (readAt (leftCode.apply₁ body) twoLess)
def right := leftCode.apply₁ (readAt (rightCode.apply₁ body) twoLess)
def offset := add.apply₂ (constNat 3 2) (sub.apply₂ (.proj 2) remaining)
def join (A : ZF.Formula) := Schema.exP (Schema.exP
  (Schema.conjP left (Schema.conjP right (fixedZF 3 A))))
def branch (j : Nat) : Program 3 :=
  let varP := nodeCode.apply₂ (constNat 3 0)
    (pairCode.apply₂ (constNat 3 j) (add.apply₂ body offset))
  let next := Schema.exP (Schema.conjP child (fixedZF 3 (graphs.succ j)))
  ifLt Rename.tag (constNat 3 1) varP
    (ifLt Rename.tag (constNat 3 2) (fixedZF 3 (graphs.zero j))
      (ifLt Rename.tag (constNat 3 3) next
        (ifLt Rename.tag (constNat 3 4) (join (graphs.add j)) (join (graphs.mul j)))))

def build (m r x : Term n)
    (h : ∀ j, Proof Δ (holds P (fst m) (.app (branch j) (Read.args termStep x r (snd m))))) :
    Proof Δ ((terms P).result m r x) := by
  let ρ := Read.args termStep x r (snd m)
  have e := (courseEquation (Δ := Δ) termStep (Travel.pair x r) (snd m)).eqTrans
    (binaryComp .pairCode (branch 0) (branch 1) ρ (.refl _) (.refl _))
  exact pack (.conjIntro
    (move ((mapOne .leftCode e).eqTrans (pairFields.left _ _)) (h 0))
    (move ((mapOne .rightCode e).eqTrans (pairFields.right _ _)) (h 1)))

def joined (C : Closed P) {ρ : Fin 3 → Term n} (A : ZF.Formula)
    (l : Proof Δ (holds P z (.app left ρ))) (u : Proof Δ (holds P z (.app right ρ))) :
    Proof Δ (holds P z (.app (join A) ρ)) :=
  existsAt C (existsAt C (combine C l (combine C u (fixedApp C z ρ A))))

end Value

end TimeTravelZF.Arithmetic.Certificate.BodyInduction
