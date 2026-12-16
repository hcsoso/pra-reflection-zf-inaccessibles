import TimeTravelZF.RoofNext

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Birth
open Script.Scan Grid
variable {s N g h x y t a b c d i j r u v : Term n}

def boundedEdge (s i j : Term n) :=
  Formula.conj (Internal.lower (count s) (.unary .succ i))
    (.conj (Internal.lower (count s) (.unary .succ j)) (mem (below s) (pair i j)))

def transferEdge (ds : Proof Δ (.eq (dots t) (dots s)))
    (down : Proof Δ (.eq (below t) (below s))) (h : Proof Δ (boundedEdge s i j)) :
    Proof Δ (boundedEdge t i j) :=
  .conjIntro (replaceBound (mapOne Lists.size ds.symmEq) (.refl _) (.conjLeft h))
    (.conjIntro (replaceBound (mapOne Lists.size ds.symmEq) (.refl _) (.conjLeft (.conjRight h)))
      (changeMem down (.conjRight (.conjRight h))))

def moveEdge (e : Proof Δ (.eq t s)) (h : Proof Δ (boundedEdge s i j)) :
    Proof Δ (boundedEdge t i j) :=
  transferEdge (mapOne .leftCode (mapOne .rightCode e))
    (mapOne .rightCode (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode e)))) h

def bornEdge (N t : Term n) (h : Proof Δ (boundedEdge s i j)) :
    Proof Δ (boundedEdge (born N s t) i j) := by
  have l := Proof.conjLeft h
  have r := Proof.conjLeft (Proof.conjRight h)
  have eq := (countNext (Δ := Δ) N s t).symmEq
  exact .conjIntro (replaceBound eq (.refl _) (withinNext l))
    (.conjIntro (replaceBound eq (.refl _) (withinNext r))
      (preserveEdge N t l r (.conjRight (.conjRight h))))

def Growth.edges {p : Program 3} {st : Term n} (G : Growth p) (k : Term n)
    (start : Proof Δ (.eq (.ternary p .zero st N) s)) (h : Proof Δ (boundedEdge s i j)) :
    Proof Δ (boundedEdge (.ternary p k st N) i j) := by
  let A := boundedEdge (.ternary p (.var 0) (rise st) (rise N)) (rise i) (rise j)
  have all : Proof Δ (.all A) := by
    refine .induction A (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,boundedEdge,Internal.lower,mem,pair,count,size,dots,below,diagram,fst,snd,
        Formula.instantiate,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
        Term.subst_one,dropRise,Term.subst,Fin.cases_zero]
      exact moveEdge start h
    · simp only [A,boundedEdge,Internal.lower,mem,pair,count,size,dots,below,diagram,fst,snd,
        atSuccessor,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
        Term.subst_one,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (moveEdge (G.step (rise N) (rise st) (.var 0)).2
        (bornEdge _ _ (.logical (.premise .zero))))
  simpa only [A,boundedEdge,Internal.lower,mem,pair,count,size,dots,below,diagram,fst,snd,
    Formula.instantiate,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
    Term.subst_one,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim k all

def prepareDown (N s x k : Term n) : Proof Δ (.eq (below (prepared N s x k)) (below s)) := by
  have board := (mapOne .rightCode (prepareEq (Δ := Δ) N s x k)).eqTrans (pairFields.right _ _)
  have rest := (mapOne .rightCode board).eqTrans (pairFields.right _ _)
  have graph := (mapOne .leftCode rest).eqTrans (pairFields.left _ _)
  have eq := unaryComp (Δ := Δ) .rightCode Code.graph (args N s x k) (.refl _)
  exact (mapOne .rightCode graph).eqTrans (eq.symmEq.eqTrans (projections N s x k).down)

def stable (N x k : Term n) (h : Proof Δ (boundedEdge s i j)) :
    Proof Δ (boundedEdge (output N s x k) i j) :=
  growLoop.edges k (loopZero N (mid N s x k)) (growIns.edges k (beginIns N s x k)
    (transferEdge (prepareDots N s x k) (prepareDown N s x k) h))

end TreeScan.Travel.Birth

end TimeTravelZF.Aux.Replay.Numeric.Internal
