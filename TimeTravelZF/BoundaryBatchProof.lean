import TimeTravelZF.BoundarySequence
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}

def inserts (L : BirthRules rel) (k : Term n) (h : Proof Δ (related rel N s p))
    (ok : Proof Δ (Internal.lower (count s) (.unary .succ x))) :
    Proof Δ (frame rel N p (instructions s x (.unary .succ k)) .one
      (source N s x (.unary .succ k))) := by
  let A := frame rel (rise N) (rise p) (instructions (rise s) (rise x) (.unary .succ (.var 0))) .one
    (source (rise N) (rise s) (rise x) (.unary .succ (.var 0)))
  have all : Proof Δ (.all A) := by
    refine .induction A (.conj (.eq _ _) (.eq _ _)) ?_ ?_
    · simpa only [A,Formula.instantiate,dropRise,instructions,source,ins,count,Travel.size,Travel.dots,Travel.fst,Travel.snd,
      frame,run,Target.runBatch,Target.packed,Target.pair,tl,related,Formula.subst,Term.subst_binary,
      Term.subst_ternary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst,Fin.cases_zero] using! insStart L x h ok
    · refine .impIntro ?_
      have step := insAdvance L (N := rise N) (s := rise s) (x := rise x) (p := rise p)
        (k := .var 0) (Δ := A :: Δ.map Formula.weaken) (.logical (.premise .zero))
      simpa only [A,atSuccessor,stepRise,instructions,source,ins,count,Travel.size,Travel.dots,Travel.fst,Travel.snd,
      frame,run,Target.runBatch,Target.packed,Target.pair,tl,related,Formula.subst,Term.subst_binary,
      Term.subst_ternary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst,Fin.cases_zero] using step
  simpa only [A,Formula.instantiate,dropRise,instructions,source,ins,count,Travel.size,Travel.dots,Travel.fst,Travel.snd,
      frame,run,Target.runBatch,Target.packed,Target.pair,tl,related,Formula.subst,Term.subst_binary,
      Term.subst_ternary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst,Fin.cases_zero] using Proof.allElim k all

def withRoofs (a k : Term n) := Term.binary Lists.append (.unary roofsCode k) a

def noRoofs (a : Term n) : Proof Δ (.eq (withRoofs a .zero) a) := by
  let step := nodeCode.apply₂ (nodeCode.apply₂ (.zero 2) (.zero 2)) (.proj 1)
  have e : Proof Δ (.eq (.unary roofsCode .zero) .zero) :=
    .equation (.recZero (.zero 0) step Fin.elim0)
  exact (mapTwo Lists.append e (.refl _)).eqTrans (Travel.catNil _)

def roofCons (k : Term n) :
    Proof Δ (.eq (.unary roofsCode (.unary .succ k)) (.binary .nodeCode .one (.unary roofsCode k))) := by
  let step := nodeCode.apply₂ (nodeCode.apply₂ (.zero 2) (.zero 2)) (.proj 1)
  let xs : Fin 2 → Term n := Fin.cases k (Fin.cases (.unary roofsCode k) Fin.elim0)
  have z : Proof Δ (.eq (.app (.zero 2) xs) .zero) := .equation (.zero xs)
  have e := (mapTwo .pairCode (leftZero (Δ := Δ)).symmEq Target.rightZero.symmEq).eqTrans
    (PairRange.allPairs .zero)
  have f := (binaryComp .nodeCode _ _ xs z z).eqTrans ((nodeEq _ _).eqTrans (mapOne .succ e))
  exact (Proof.equation (.recSucc (.zero 0) step Fin.elim0 k)).eqTrans
    (binaryComp .nodeCode _ (.proj 1) xs f (.equation (.proj 1 xs)))

def roofAdvance (L : BirthRules rel)
    (h : Proof Δ (frame rel N p (withRoofs a k) .one (loop N s k))) :
    Proof Δ (frame rel N p (withRoofs a (.unary .succ k)) .one (loop N s (.unary .succ k))) :=
  change ((mapTwo Lists.append (roofCons k) (.refl a)).eqTrans (Travel.catCons _ _ _))
    (loopNext N s k) (advance h (L.roof _ _ _ (.conjRight h)))

def roofs (L : BirthRules rel) (k : Term n) (h : Proof Δ (frame rel N p a .one s)) :
    Proof Δ (frame rel N p (withRoofs a k) .one (loop N s k)) := by
  let A := frame rel (rise N) (rise p) (withRoofs (rise a) (.var 0)) .one
    (loop (rise N) (rise s) (.var 0))
  have all : Proof Δ (.all A) := by
    refine .induction A (.conj (.eq _ _) (.eq _ _)) ?_ ?_
    · simpa only [A,Formula.instantiate,dropRise,withRoofs,loop,
      frame,run,Target.runBatch,Target.packed,Target.pair,tl,related,Formula.subst,Term.subst_binary,
      Term.subst_ternary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst,Fin.cases_zero] using change (noRoofs a) (loopZero N s) h
    · refine .impIntro ?_
      have step := roofAdvance L (N := rise N) (s := rise s) (a := rise a) (p := rise p)
        (k := .var 0) (Δ := A :: Δ.map Formula.weaken) (.logical (.premise .zero))
      simpa only [A,atSuccessor,stepRise,withRoofs,loop,
      frame,run,Target.runBatch,Target.packed,Target.pair,tl,related,Formula.subst,Term.subst_binary,
      Term.subst_ternary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst,Fin.cases_zero] using step
  simpa only [A,Formula.instantiate,dropRise,withRoofs,loop,
      frame,run,Target.runBatch,Target.packed,Target.pair,tl,related,Formula.subst,Term.subst_binary,
      Term.subst_ternary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst,Fin.cases_zero] using Proof.allElim k all

def batch (L : BirthRules rel) (h : Proof Δ (related rel N s p))
    (ok : Proof Δ (Internal.lower (count s) (.unary .succ x))) (pos : Proof Δ (nonzeroTerm k)) :
    Proof Δ (linked rel N (.unary .succ (loop N (source N s x k) k))
      (.unary Machine.extract (run N p (withRoofs (instructions s x k) k)))) := by
  have e : Proof Δ (.eq k (.unary .succ (.unary .pred k))) := .impElim (zeroCases _) pos
  have codes := mapThree insCode e (.refl x) (.refl (count s))
  have src := mapThree Draw.insertRun e (.refl (Target.pair s x)) (.refl N)
  exact finish (roofs L k (change codes src (inserts L _ h ok)))

def batchLive (s x : Term n) (pos : Proof Δ (nonzeroTerm k)) :
    Proof Δ (nonzeroTerm (withRoofs (instructions s x k) k)) := by
  have e : Proof Δ (.eq k (.unary .succ (.unary .pred k))) := .impElim (zeroCases _) pos
  have h := (mapOne roofsCode e).eqTrans (roofCons _)
  have eq := (mapTwo Lists.append h (.refl (instructions s x k))).eqTrans (Travel.catCons _ _ _)
  exact liveEq eq.symmEq (nodeLive _ _)

end TimeTravelZF.Inaccessible.Deduction.Sequence
