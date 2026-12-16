import TimeTravelZF.ScanStep

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script.Scan

def runFirst (f : Program 2) (s d : Term n) :
    Proof Δ (.eq (.binary (scriptRun f) (.unary .succ d) s)
      (.binary (scriptRun f) d (.unary (scriptStep f) s))) := by
  have e := (succAdd (Δ := Δ) .zero d).eqTrans (mapOne .succ (zeroAdd d))
  have first := (runNext (Δ := Δ) f .zero s).eqTrans (mapOne (scriptStep f) (runZero _ _))
  exact (mapTwo (scriptRun f) e.symmEq (.refl s)).eqTrans ((runAdd f .one s d).eqTrans
    (mapTwo (scriptRun f) (.refl d) first))

variable (test : Program 3) {x l a b : Term n}

def resultNext (x l a b : Term n) : Proof Δ (.eq (result test (.binary .nodeCode x l) a b)
    (.binary (scriptRun (expand test)) (.unary Lists.size l) (next test x l a b))) :=
  (mapTwo (scriptRun _) (sizeCons x l) (.refl _)).eqTrans ((runFirst _ _ _).eqTrans
    (mapTwo (scriptRun _) (.refl _) (stepEq _ _ _ _ _)))

structure Heads (Δ : List (Formula n)) (x a b : Term n) where
  address : Proof Δ (nonzeroTerm a)
  witness : Proof Δ (nonzeroTerm b)
  row : Proof Δ (.eq (.ternary test x (hd a) (hd b)) .one)

def headsOf (h : Proof Δ (matchesAt test (.binary .nodeCode x l) a b)) :
    Heads test Δ x a b := by
  have e := (resultNext test x l a b).symmEq.eqTrans h
  have live : Proof Δ (nonzeroTerm (next test x l a b)) := by
    refine .impIntro (.impElim (.succNotZero (.binary .nodeCode (.binary .pairCode .zero .zero) .zero)) ?_)
    exact (PRA.under _ e.symmEq).eqTrans
      ((mapTwo (scriptRun _) (.refl _) assumeEq).eqTrans (failedRun _ _))
  have ha := needLive live
  have rest := liveEq (passLive ha) live
  have hb := needLive rest
  exact ⟨ha, hb, needOne (liveEq (passLive hb) rest)⟩

def peel (l : Term n) (h : Heads test Δ x a b) :
    Proof Δ (.eq (result test (.binary .nodeCode x l) a b) (result test l (tl a) (tl b))) := by
  have e : Proof Δ (.eq (next test x l a b) (pack l (tl a) (tl b))) :=
    (passLive h.address).eqTrans ((passLive h.witness).eqTrans (passOne h.row))
  exact (resultNext _ _ _ _ _).eqTrans (mapTwo (scriptRun _) (.refl _) e)

def checked (l a b : Term n) :=
  Formula.eq (.ternary (check test) (.unary .succ l) a b) .one

structure Popped (Δ : List (Formula n)) (x l a b : Term n) where
  address : Proof Δ (.eq a (.binary .nodeCode (hd a) (tl a)))
  witness : Proof Δ (.eq b (.binary .nodeCode (hd b) (tl b)))
  row : Proof Δ (.eq (.ternary test x (hd a) (hd b)) .one)
  rest : Proof Δ (checked test l (tl a) (tl b))

def pop (ok : Proof Δ (checked test (.binary .nodeCode x l) a b)) :
    Popped test Δ x l a b := by
  have h := elimCheck test ok
  have r := headsOf test h
  exact ⟨(PairRange.nonempty r.address).symmEq, (PairRange.nonempty r.witness).symmEq,
    r.row, introCheck test ((peel test l r).symmEq.eqTrans h)⟩

def nodeLive (a t : Term n) : Proof Δ (nonzeroTerm (.binary .nodeCode a t)) :=
  .impIntro (.impElim (.succNotZero _) ((nodeEq a t).symmEq.eqTrans assumeEq))

def push {v w : Term n} (row : Proof Δ (.eq (.ternary test x v w) .one))
    (ok : Proof Δ (checked test l a b)) :
    Proof Δ (checked test (.binary .nodeCode x l) (.binary .nodeCode v a) (.binary .nodeCode w b)) := by
  have h : Heads test Δ x (.binary .nodeCode v a) (.binary .nodeCode w b) :=
    ⟨nodeLive _ _, nodeLive _ _,
      (mapThree test (.refl _) (headEq _ _) (headEq _ _)).eqTrans row⟩
  have e := mapThree (check test) (Proof.refl (Δ := Δ) (.unary .succ l)) (tailEq v a) (tailEq w b)
  exact introCheck test ((peel test l h).eqTrans (elimCheck test (e.eqTrans ok)))

def singleton (ok : Proof Δ (checked test (.binary .nodeCode x .zero) a b)) :
    Proof Δ (.conj (.eq a (.binary .nodeCode (hd a) .zero))
      (.conj (.eq b (.binary .nodeCode (hd b) .zero)) (.eq (.ternary test x (hd a) (hd b)) .one))) := by
  have h := pop test ok
  have e := emptyOnly test h.rest
  exact .conjIntro (h.address.eqTrans (mapTwo .nodeCode (.refl _) (.conjLeft e)))
    (.conjIntro (h.witness.eqTrans (mapTwo .nodeCode (.refl _) (.conjRight e))) h.row)

end Script.Scan

end TimeTravelZF.Aux.Replay.Numeric.Internal
