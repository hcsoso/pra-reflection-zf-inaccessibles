import TimeTravelZF.CounterTrail
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Numerals
open Rename
variable {r k i j u v : Term n} {f : Program 2}

variable {g b w q h : Term n}

def conditions (p w d g i : Term n) :=
  Formula.conj (Internal.lower p i) (.conj (inScope d g) (.conj (present g (start w))
    (.conj (present g (law w)) (present g (negCode (existsNum i w))))))

def claim (p w d g b i : Term n) :=
  let here := atLevel p w g i
  Formula.imp (conditions p w d here i) (segment (script i w) d here b (total i))

theorem plain (p w d g b i : Term n) : QuantifierFree (claim p w d g b i) :=
  .imp (.conj (.eq _ _) (.conj (.imp (.eq _ _) .falsum)
    (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))) (segmentQF _ _ _ _ _)

def firstCase (p w d g b : Term n) : Proof Δ (claim p w d g b .zero) := by
  let G := atLevel p w g .zero
  let P := conditions p w d G .zero
  have h : Proof (P :: Δ) P := .logical (.premise .zero)
  have ctx := Proof.conjRight h
  have ys := Proof.conjRight ctx
  have sub := initialRun b (.conjLeft ctx) (.conjLeft ys) (.conjRight (.conjRight ys))
  exact .impIntro (moveScript (scriptZero _).symmEq (moveLength totalZero.symmEq sub))

def previous (h : Proof Δ (conditions p w d g (.unary .succ i))) :
    Proof Δ (conditions p w d (addNo i w g) i) := by
  have ctx := Proof.conjRight h
  have ys := Proof.conjRight ctx
  have fit := available i (.conjLeft ctx) (.conjLeft ys)
  exact .conjIntro (withinPrev (.conjLeft h)) (.conjIntro
    (scopeCons (negateFit fit) (.conjLeft ctx))
    (.conjIntro (presentTail _ (.conjLeft ys))
      (.conjIntro (presentTail _ (.conjLeft (.conjRight ys))) (presentHead _ _))))

def transport (e : Proof Δ (.eq h g)) (ok : Proof Δ (conditions p w d g i)) :
    Proof Δ (conditions p w d h i) := by
  have ctx := Proof.conjRight ok
  have ys := Proof.conjRight ctx
  have facts := Proof.conjRight ys
  exact .conjIntro (.conjLeft ok) (.conjIntro
    (liveEq (mapTwo contextScope e.symmEq (.refl d)) (.conjLeft ctx))
    (.conjIntro (memTransport e (.refl _) (.conjLeft ys))
      (.conjIntro (memTransport e (.refl _) (.conjLeft facts))
        (memTransport e (.refl _) (.conjRight facts)))))

def nextCase (ih : Proof Δ (claim p w d g b i)) :
    Proof Δ (claim p w d g b (.unary .succ i)) := by
  let G := atLevel p w g (.unary .succ i)
  let P := conditions p w d G (.unary .succ i)
  have h : Proof (P :: Δ) P := .logical (.premise .zero)
  have e := levelEq w g (Proof.conjLeft h)
  have sub := moveContext e (Proof.impElim (PRA.under P ih) (transport e (previous h)))
  have ctx := Proof.conjRight h
  have ys := Proof.conjRight ctx
  have facts := Proof.conjRight ys
  have run := growRun (.conjLeft ctx) (.conjLeft ys) (.conjLeft facts) (.conjRight facts) sub
  exact .impIntro (moveScript (scriptNext _ _).symmEq (moveLength (totalNext _).symmEq run))

theorem substClaim {m : Nat} (σ : Fin m → Term n) (p w d g b i : Term m) :
    (claim p w d g b i).subst σ =
      claim (p.subst σ) (w.subst σ) (d.subst σ) (g.subst σ) (b.subst σ) (i.subst σ) := by
  simp only [claim,conditions,atLevel,path,bundle,script,total,segment,Counter.stack,Script.Scan.frame,
    TreeScan.push,start,law,slots,base,block,existsNum,body,memAt,num,existsCode,sourceJoin,
    joinCode,tagTerm,negCode,inScope,present,Internal.lower,nonzeroTerm,Formula.neg,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,
    substShape,substLit]
  rfl

/-- Quantifier-free induction on the suffix of the proof being built.
The context is calculated from the original target and the suffix index. -/
def iterateClaim (p w d g b : Term n) : Proof Δ (claim p w d g b p) := by
  let A := claim (rise p) (rise w) (rise d) (rise g) (rise b) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (plain _ _ _ _ _ _) ?_ ?_
    · simp only [A,Formula.instantiate,substClaim,dropRise,Term.subst,Fin.cases_zero]
      exact firstCase _ _ _ _ _
    · simp only [A,atSuccessor,substClaim,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (nextCase (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substClaim,dropRise,Term.subst,Fin.cases_zero]
    using Proof.allElim p all

def refuteDenial (b : Term n) (scope : Proof Δ (inScope d g))
    (yes : Proof Δ (present g (start w))) (step : Proof Δ (present g (law w)))
    (no : Proof Δ (present g (negCode (existsNum p w)))) :
    Proof Δ (segment (script p w) d g b (total p)) := by
  have h : Proof Δ (conditions p w d g p) :=
    .conjIntro (withinSelf _) (.conjIntro scope (.conjIntro yes (.conjIntro step no)))
  have e := root (Δ := Δ) p w g
  exact moveContext e (.impElim (iterateClaim _ _ _ _ _) (transport e h))

end Numerals

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
