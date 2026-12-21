import TimeTravelZF.CertificateLookupLift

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


def state (f : Program 1) (d r e : Term n) := checked r (W e) (G e) (goal f d e)
def request (f : Program 1) (d r e : Term n) :=
  Formula.conj (inputs e) (.conj (active (.unary .succ d) e) (state f d r e))

def update (safe : Safe f) :
    Row [request f (.var (n := 3) 0) (.var 1) (.var 2)] (W (.var 2)) (G (.var 2))
      (goal f (.unary .succ (.var 0)) (.var 2)) := by
  let A := request f (.var (n := 3) 0) (.var 1) (.var 2)
  have h : Proof [A] A := .logical (.premise .zero)
  exact advance safe h.conjLeft.conjLeft h.conjLeft.conjRight h.conjRight.conjLeft
    ⟨_,h.conjRight.conjRight⟩

def program (safe : Safe f) : Program 2 :=
  .recNat (initial safe).programOf (update safe).programOf

def run (safe : Safe f) (d e : Term n) := Term.binary (program safe) d e

def boot (safe : Safe f) (h : Proof Δ (inputs e)) :
    Proof Δ (state f .zero (run safe .zero e) e) := by
  let σ : Fin 1 → Term n := Fin.cases e Fin.elim0
  have ok : Proof Δ ((inputs (.var (n := 1) 0)).subst σ) := by
    simpa only [inputs,envOk,expression,W,G,T,head,rest,Formula.subst,Term.subst_binary,
      Term.subst_unary,Term.subst_one,Term.subst,σ,Fin.cases_zero] using h
  have v := (initial safe).runAt σ ok
  simp only [goal,lookup,atAddress,prepare,Bool.false_eq_true,↓reduceIte,result,instanceOf,arrow,cons,W,G,T,L,seed,head,rest,
    drop,Term.subst_binary,Term.subst_unary,Term.subst_zero,numberSubst,Term.subst,σ,
    Fin.cases_zero] at v
  exact (mapOne (course Base.proofStep)
    (recBase e (initial safe).programOf (update safe).programOf)).eqTrans v

def tick (safe : Safe f) (h : Proof Δ (request f d (run safe d e) e)) :
    Proof Δ (state f (.unary .succ d) (run safe (.unary .succ d) e) e) := by
  let σ : Fin 3 → Term n := Fin.cases d (Fin.cases (run safe d e) (Fin.cases e Fin.elim0))
  have ok : Proof Δ ((request f (.var (n := 3) 0) (.var 1) (.var 2)).subst σ) := by
    simp only [request,inputs,active,state,checked,seq,goal,lookup,atAddress,prepare,Bool.false_eq_true,↓reduceIte,result,
      instanceOf,arrow,cons,W,G,T,L,seed,head,rest,drop,envOk,expression,nonzeroTerm,
      Formula.neg,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
      Term.subst_one,numberSubst,Term.subst]
    exact h
  have v := (update safe).runAt σ ok
  simp only [goal,lookup,atAddress,prepare,Bool.false_eq_true,↓reduceIte,result,instanceOf,arrow,cons,W,G,T,L,seed,head,rest,
    drop,Term.subst_binary,Term.subst_unary,numberSubst,Term.subst] at v
  exact (mapOne (course Base.proofStep)
    (recStep d e (initial safe).programOf (update safe).programOf)).eqTrans v

end TimeTravelZF.Arithmetic.Certificate.AnswerCode.Route.Introduction
