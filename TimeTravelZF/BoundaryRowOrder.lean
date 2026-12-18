import TimeTravelZF.BoundaryRowSuffix
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Prefix
variable {P Q Y Z : Term n}

def composePut (hu : Proof Δ (inBoard k b u)) (hx : Proof Δ (inBoard k b x))
    (edge : Proof Δ (mem (down b) (pair u x))) (M p c : Term n) :
    Proof Δ (mem (down (put k M p b c x)) (pair u (width k b))) := by
  let i := level k b x
  let e := Term.binary (Machine.insertEdges k) b x
  have widthEq := newWidth (Δ := Δ) k M p b c i .zero e
  have graph := (downAfter (Δ := Δ) k M p b c i .zero e).eqTrans
    (mapOne .rightCode (closeEq _ _ _ _))
  have left := Permanent.preserve M p c i .zero e hu hx edge
  have right := insertEdge M p c hx
  exact changeMem graph (Merge.chain _
    (replaceBound widthEq.symmEq (.refl _) (withinNext hu))
    (replaceBound widthEq.symmEq (.refl _) (withinNext hx))
    (replaceBound widthEq.symmEq (.refl _) (withinSelf _))
    (changeMem graph.symmEq left) (changeMem graph.symmEq right))

def earlier (k : Nat) (M p b x u i : Term n) :=
  let B := boardAt k M p b x i
  Formula.conj (inBoard k B u) (mem (down B) (pair u (point k b i)))

def reindex (eq : Proof Δ (.eq j i)) (old : Proof Δ (earlier k M p b x u i)) :
    Proof Δ (earlier k M p b x u j) := by
  have code := mapThree Zero.PR.insCode (mapOne .succ eq) (.refl x) (.refl (width k b))
  have run := mapTwo (Machine.batchFold k) code (.refl (pair M (pair p b)))
  have board := mapOne .rightCode (mapOne .rightCode (mapOne .pred run))
  have gr := mapOne .rightCode (mapOne .leftCode (mapOne .rightCode board))
  exact .conjIntro (replaceBound (mapOne (Machine.width k) board.symmEq) (.refl _) (.conjLeft old))
    ((mapTwo Lists.member gr (mapTwo .pairCode (.refl _) (mapTwo .add (.refl _) eq))).eqTrans
      (.conjRight old))

def afterInsert (ok : Proof Δ (stage k M p b x i))
    (hu : Proof Δ (inBoard k (boardAt k M p b x i) u))
    (edge : Proof Δ (mem (down (put k M (pagesAt k M p b x i) (boardAt k M p b x i) .one
      (point k b i))) (pair u (width k (boardAt k M p b x i))))) :
    Proof Δ (earlier k M p b x u (.unary .succ i)) := by
  have board := rightField (readBack (nextOutput ok))
  have gr := mapOne .rightCode (mapOne .leftCode (mapOne .rightCode board))
  have pt := (addSucc (width k b) i).eqTrans (Proof.conjRight ok).symmEq
  exact .conjIntro (replaceBound (mapOne (Machine.width k) board.symmEq) (.refl _)
    (Reserve.after _ _ _ _ _ _ hu))
    ((mapTwo Lists.member gr (mapTwo .pairCode (.refl _) pt)).eqTrans edge)

def adjacent (ok : Proof Δ (stage k M p b x i)) :
    Proof Δ (earlier k M p b x (point k b i) (.unary .succ i)) :=
  afterInsert ok (active ok) (insertEdge _ _ _ (active ok))

def advanceOrder (ok : Proof Δ (stage k M p b x i)) (old : Proof Δ (earlier k M p b x u i)) :
    Proof Δ (earlier k M p b x u (.unary .succ i)) :=
  afterInsert ok (.conjLeft old) (composePut (.conjLeft old) (active ok) (.conjRight old) _ _ _)

def orderLaw (k : Nat) (M p b x i d : Term n) :=
  Formula.imp (inBoard k b x) (earlier k M p b x (point k b i) (.binary .add (.unary .succ i) d))

theorem substOrder {m : Nat} (σ : Fin n → Term m) (k : Nat) (M p b x i d : Term n) :
    (orderLaw k M p b x i d).subst σ =
      orderLaw k (M.subst σ) (p.subst σ) (b.subst σ) (x.subst σ) (i.subst σ) (d.subst σ) := by
  simp only [orderLaw,earlier,inBoard,Internal.lower,point,down,mem,boardAt,output,Permanent.run,
    runBatch,Target.pair,batchCode,width,pair,tl,fst,snd,Formula.subst,Term.subst_binary,
    Term.subst_ternary,Term.subst_unary,Term.subst_one]

def orderStep (ih : Proof Δ (orderLaw k M p b x i d)) :
    Proof Δ (orderLaw k M p b x i (.unary .succ d)) := by
  have hx : Proof (inBoard k b x :: Δ) (inBoard k b x) := assumeEq
  have prev := Proof.impElim (PRA.under _ ih) hx
  exact .impIntro (reindex (addSucc _ _) (advanceOrder (success M p _ hx) prev))

def allDistances (k : Nat) (M p b x i d : Term n) :
    Proof Δ (orderLaw k M p b x i d) := by
  let A := orderLaw k (rise M) (rise p) (rise b) (rise x) (rise i) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.conj (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,substOrder,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (reindex (addZero _) (adjacent (success M p i assumeEq)))
    · simp only [A,atSuccessor,substOrder,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (orderStep (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substOrder,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim d all

def strict (M p : Term n) (hx : Proof Δ (inBoard k b x))
    (lt : Proof Δ (Internal.lower j (.unary .succ i))) :
    Proof Δ (earlier k M p b x (point k b i) j) :=
  reindex lt.symmEq (.impElim (allDistances k M p b x i (.binary .sub j (.unary .succ i))) hx)

end Prefix
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
