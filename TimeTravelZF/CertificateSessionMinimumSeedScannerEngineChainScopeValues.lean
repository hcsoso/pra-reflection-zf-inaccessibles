import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainScopeFixed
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

def terms : Spec := ⟨termArity,doubleP,termStep,pairTest predicate,true⟩
def forms : Spec := ⟨formulaArity,.proj 0,formStep,predicate,false⟩
def varWidth (x y : Term n) := next3 (.binary .add x y)

def positive (h : Proof Δ (Internal.lower r (.unary .succ a))) : Proof Δ (nonzeroTerm r) :=
  positiveOf (extendBound h (incBound (fitOfGap (zeroAdd a))))
def down (h : Proof Δ (Internal.lower w r)) (l : Proof Δ (nonzeroTerm r)) :
    Proof Δ (Internal.lower w (.unary .pred r)) :=
  withinPrev (replaceBound (.refl _) (Proof.impElim (zeroCases r) l) h)

def oneEq (h : Proof Δ (Internal.lower (snd m) r)) (l : Proof Δ (nonzeroTerm r)) :
    Proof Δ (.eq (terms.width m (.unary .pred r)) (.unary .succ (terms.width m r))) :=
  mapOne .succ (mapOne .succ (mapOne .succ ((mapTwo .add (.refl (fst m))
    (Rename.descendDepth h l)).eqTrans (addSucc _ _))))

def twoEq (h : Proof Δ (Internal.lower (snd m) r))
    (l : Proof Δ (Internal.lower r (.unary .succ (.unary .succ a)))) :
    Proof Δ (.conj (Internal.lower (snd m) (minusTwo r))
      (.eq (terms.width m (minusTwo r)) (.unary .succ (.unary .succ (terms.width m r))))) := by
  let p := positive l
  let q := positive (prevAllowance l)
  let u := down h p
  exact .conjIntro (replaceBound (.refl _) (reduced r).symmEq (down u q))
    (((terms.widthEq m (reduced r)).eqTrans (oneEq u q)).eqTrans (mapOne .succ (oneEq h p)))

def variableBound (lt : Proof Δ (Internal.lower w (.unary .succ x))) (d : Term n) :
    Proof Δ (Internal.lower (varWidth w d) (.unary .succ (.binary .add x (.binary .add (.numeral 2) d)))) := by
  let q := Term.binary .sub w (.unary .succ x)
  have e : Proof Δ (Internal.lower (.binary .add w d) (.binary .add (.unary .succ x) d)) :=
    fitOfGap (((addAssoc _ d q).eqTrans (mapTwo .add (.refl _) (addComm d q))).eqTrans
      ((addAssoc _ q d).symmEq.eqTrans (mapTwo .add lt (.refl d))))
  have f := (succAdd (Δ := Δ) .one d).eqTrans
    (mapOne .succ ((succAdd .zero d).eqTrans (mapOne .succ (zeroAdd d))))
  have g := (mapTwo .add (.refl x) f).eqTrans ((addSucc x _).eqTrans (mapOne .succ (addSucc x d)))
  exact replaceBound (.refl _) (mapOne .succ g.symmEq)
    (incBound (incBound (replaceBound (.refl _) (succAdd _ _) (extendBound
      (fitOfGap ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _)))) e))))

namespace Values
open Value (branch join left right)
def build (m r x : Term n)
    (h : ∀ j : Nat, j < 2 → Proof Δ (holds predicate (terms.width m r)
      (.app (branch j) (Read.args termStep x r (snd m))))) :
    Proof Δ (terms.result m r x) := by
  let ρ := Read.args termStep x r (snd m)
  have e := (courseEquation (Δ := Δ) termStep (Travel.pair x r) (snd m)).eqTrans
    (binaryComp .pairCode (branch 0) (branch 1) ρ (.refl _) (.refl _))
  exact pack (.conjIntro
    (move ((mapOne .leftCode e).eqTrans (pairFields.left _ _)) (h 0 (by decide)))
    (move ((mapOne .rightCode e).eqTrans (pairFields.right _ _)) (h 1 (by decide))))

def joined {ρ : Fin 3 → Term n} (A : ZF.Formula) (sc : A.Scoped 5)
    (l : Proof Δ (holds predicate (.unary .succ (.unary .succ (next3 z))) (.app left ρ)))
    (u : Proof Δ (holds predicate (.unary .succ (.unary .succ (next3 z))) (.app right ρ))) :
    Proof Δ (holds predicate (next3 z) (.app (join A) ρ)) :=
  existsAt (existsAt (combine l (combine u (fixed ρ A sc (cover 5 z)))))

def variableRule (m r x : Term n) : terms.Case m r (cons .zero x) := by
  intro Γ _ ok _ _
  let v := Read.args termStep (cons .zero x) r (snd m)
  have h := variableBound (Bounds.variableBound ok) (distance m r)
  refine build _ _ _ (fun j hj => ?_)
  unfold Value.branch
  refine hit (Read.top termStep 0 x r (snd m)) ?_
  have p : Proof Γ (.eq (.app (.proj 2) v) (snd m)) := .equation (.proj 2 v)
  let z := Term.binary .add (fst m) (distance m r)
  have e := binaryComp .add _ _ v (Read.payload (Δ := Γ) termStep 0 x r (snd m))
    (binaryComp .add _ _ v (constantAt 2 _) (binaryComp .sub _ _ v p (Read.allowance _ _ _ _)))
  exact move (binaryComp .nodeCode _ _ v (constantAt 0 _) (binaryComp .pairCode _ _ v (constantAt j _) e))
    (give (Clauses.atomScope 0 (by decide) (cover 3 z j (by omega)) h))

def zeroRule (m r x : Term n) : terms.Case m r (cons .one x) := by
  intro Γ _ _ _ _
  refine build _ _ _ (fun j hj => ?_)
  unfold Value.branch
  have e := Read.top (Δ := Γ) termStep 1 x r (snd m)
  exact skip 1 e rfl (hit e (fixed _ (graphs.zero j) (ZF.Omega.scoped_zero (by omega : j < 3))
    (cover 3 (.binary .add (fst m) (distance m r)))))

end Values

end Scope
end TimeTravelZF.Arithmetic.Certificate.BodyInduction
