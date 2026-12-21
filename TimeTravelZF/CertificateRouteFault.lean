import TimeTravelZF.CertificateRouteSeek

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}

namespace Plan
variable (P : Plan)



def acceptsMove (h : Proof Δ (.eq x y)) (v : Proof Δ (P.accepts y e)) :
    Proof Δ (P.accepts x e) :=
  (mapOne headP (mapOne headP (mapTwo P.machine h (.refl e)))).eqTrans v

def rejectedMove (h : Proof Δ (.eq x y)) (v : Proof Δ (P.accepts y e).neg) :
    Proof Δ (P.accepts x e).neg :=
  .impIntro ((PRA.under _ v).impElim (P.acceptsMove (PRA.under _ h.symmEq)
    (.logical (.premise .zero))))

def sizeOfList (x : Term n) := Term.unary Lists.size x

def fault (x e : Term n) :=
  let r := P.remaining x e
  Formula.conj (.eq (sizeOfList x) (.binary .add (P.offset x e) (sizeOfList r)))
    (.conj (P.accepts r e).neg (P.accepts (rest r) e))

def searchLaw (x e : Term n) := Formula.conj (.eq (head (P.seek x e)) x)
  (.imp (P.accepts x e).neg (P.fault x e))

def frontFault (h : Proof Δ (.eq (head (P.seek y e)) y))
    (ok : Proof Δ (P.accepts y e)) (bad : Proof Δ (P.accepts (cons x y) e).neg) :
    Proof Δ (P.fault (cons x y) e) := by
  have z := P.atFront x h ok
  have r := (mapTwo Lists.drop z (.refl (cons x y))).eqTrans (dropZero _)
  have count := (mapTwo .add z (mapOne Lists.size r)).eqTrans (zeroAdd _)
  exact .conjIntro count.symmEq (.conjIntro (P.rejectedMove r bad)
    (P.acceptsMove ((mapOne headP r).eqTrans (pairFields.headNode _ _)) ok))

def laterFault (x : Term n) (ih : Proof Δ (P.searchLaw y e))
    (no : Proof Δ (P.accepts y e).neg) : Proof Δ (P.fault (cons x y) e) := by
  have old := ih.conjRight.impElim no
  have j := P.later x ih.conjLeft no
  have r := (mapTwo Lists.drop j (.refl (cons x y))).eqTrans (dropCons _ _ _)
  have count := (mapTwo .add j (mapOne Lists.size r)).eqTrans (succAdd _ _)
  exact .conjIntro ((sizeCons x y).eqTrans ((mapOne .succ old.conjLeft).eqTrans count.symmEq))
    (.conjIntro (P.rejectedMove r old.conjRight.conjLeft)
      (P.acceptsMove (mapOne headP r) old.conjRight.conjRight))

def searchNil (e : Term n) : Proof Δ (P.searchLaw .zero e) :=
  .conjIntro (P.seekNil e) (.impIntro (.absurd (.impElim
    (.logical (.premise .zero)) (P.acceptNil e))))

def searchCons (x y e : Term n) (ih : Proof Δ (P.searchLaw y e)) :
    Proof Δ (P.searchLaw (cons x y) e) := by
  refine .conjIntro (P.seekCons x ih.conjLeft) (.impIntro ?_)
  refine TreeScan.Orient.split (P.accepts y e) ?_ ?_
  · exact P.frontFault (PRA.under _ (PRA.under _ ih.conjLeft))
      (.logical (.premise .zero)) (.logical (.premise (.succ .zero)))
  · exact P.laterFault x (PRA.under _ (PRA.under _ ih)) (.logical (.premise .zero))

theorem searchSub (x e : Term n) :
    (P.searchLaw (.var (n := 2) 0) (.var 1)).subst (slots x e) = P.searchLaw x e := by
  simp only [searchLaw,fault,remaining,sizeOfList,offset,seek,accepts,flagAt,head,rest,run,
    Formula.neg,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst,
    slots,Fin.cases_zero]
  rfl

def findFault (no : Proof Δ (P.accepts x e).neg) : Proof Δ (P.fault x e) :=
  (inductionOn P.searchLaw (.conj (.eq _ _) (.imp (.imp (.eq _ _) .falsum)
    (.conj (.eq _ _) (.conj (.imp (.eq _ _) .falsum) (.eq _ _))))) P.searchSub
      P.searchNil P.searchCons x e).conjRight.impElim no

end Plan

end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode