import TimeTravelZF.TripAgreementLink

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

def boundedSame (s i j : Term n) :=
  Formula.conj (Internal.lower (count s) (.unary .succ i))
    (.conj (Internal.lower (count s) (.unary .succ j)) (mem (graph s) (pair i j)))

def transferSame (ds : Proof Δ (.eq (dots t) (dots s)))
    (down : Proof Δ (.eq (graph t) (graph s))) (h : Proof Δ (boundedSame s i j)) :
    Proof Δ (boundedSame t i j) :=
  .conjIntro (replaceBound (mapOne Lists.size ds.symmEq) (.refl _) (.conjLeft h))
    (.conjIntro (replaceBound (mapOne Lists.size ds.symmEq) (.refl _) (.conjLeft (.conjRight h)))
      (changeMem down (.conjRight (.conjRight h))))

def moveSame (e : Proof Δ (.eq t s)) (h : Proof Δ (boundedSame s i j)) :
    Proof Δ (boundedSame t i j) :=
  transferSame (mapOne .leftCode (mapOne .rightCode e))
    (mapOne .leftCode (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode e)))) h

def bornSame (N t : Term n) (h : Proof Δ (boundedSame s i j)) :
    Proof Δ (boundedSame (born N s t) i j) := by
  have l := Proof.conjLeft h
  have r := Proof.conjLeft (Proof.conjRight h)
  have eq := (countNext (Δ := Δ) N s t).symmEq
  exact .conjIntro (replaceBound eq (.refl _) (withinNext l))
    (.conjIntro (replaceBound eq (.refl _) (withinNext r))
      (changeMem ((graphEq N s t).eqTrans (mapOne .leftCode (updateEq s t)))
        (satSingle _ (withinNext l) (withinNext r) (direct (.conjRight (.conjRight h))))))

def runSame {p : Program 3} {st : Term n} (G : Growth p) (k : Term n)
    (start : Proof Δ (.eq (.ternary p .zero st N) s)) (h : Proof Δ (boundedSame s i j)) :
    Proof Δ (boundedSame (.ternary p k st N) i j) := by
  let A := boundedSame (.ternary p (.var 0) (rise st) (rise N)) (rise i) (rise j)
  have all : Proof Δ (.all A) := by
    refine .induction A (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,boundedSame,Internal.lower,mem,pair,count,size,dots,Travel.graph,fst,snd,
        Formula.instantiate,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
        Term.subst_one,dropRise,Term.subst,Fin.cases_zero]
      exact moveSame start h
    · simp only [A,boundedSame,Internal.lower,mem,pair,count,size,dots,Travel.graph,fst,snd,
        atSuccessor,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
        Term.subst_one,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (moveSame (G.step (rise N) (rise st) (.var 0)).2
        (bornSame _ _ (.logical (.premise .zero))))
  simpa only [A,boundedSame,Internal.lower,mem,pair,count,size,dots,Travel.graph,fst,snd,
    Formula.instantiate,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
    Term.subst_one,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim k all

def prepareSame (N s x k : Term n) : Proof Δ (.eq (graph (Birth.prepared N s x k)) (graph s)) := by
  have board := (mapOne .rightCode (prepareEq (Δ := Δ) N s x k)).eqTrans (pairFields.right _ _)
  have rest := (mapOne .rightCode board).eqTrans (pairFields.right _ _)
  have graph := (mapOne .leftCode rest).eqTrans (pairFields.left _ _)
  let ys := Birth.args N s x k
  have boardArg := unaryComp (Δ := Δ) .rightCode (.proj 1) ys (.equation (.proj 1 ys))
  have dg := unaryComp .leftCode _ ys (unaryComp .rightCode _ ys boardArg)
  exact mapOne .leftCode (graph.eqTrans dg)

def drawSame (N x k : Term n) (h : Proof Δ (boundedSame s i j)) :
    Proof Δ (boundedSame (output N s x k) i j) :=
  runSame growLoop k (loopZero N (mid N s x k)) (runSame growIns k (beginIns N s x k)
    (transferSame (prepareDots N s x k) (prepareSame N s x k) h))


def draw (N t k : Term n) (h : Proof Δ (linked s u a v i x y)) :
    Proof Δ (linked (output N s t k) u a v i x y) :=
  .conjIntro (.conjLeft h) (.conjIntro (.conjLeft (.conjRight h))
    (.conjIntro (.conjLeft (.conjRight (.conjRight h)))
      (drawSame N t k (.conjRight (.conjRight (.conjRight h))))))

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
