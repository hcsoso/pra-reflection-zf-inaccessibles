import TimeTravelZF.CertificateLookupForward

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


def first (h : Proof Δ (.eq e (cons a b))) : Proof Δ (.eq (head e) a) :=
  (mapOne tailP h).eqTrans (pairFields.tailNode a b)
def second (h : Proof Δ (.eq e (cons a b))) : Proof Δ (.eq (rest e) b) :=
  (mapOne headP h).eqTrans (pairFields.headNode a b)

def changeLookup (f : Program 1) (ht : Proof Δ (.eq (T e) t))
    (hp : Proof Δ (.eq (seed e) p)) (hl : Proof Δ (.eq x y)) :
    Proof Δ (.eq (lookup false f (T e) x (seed e)) (lookup false f t y p)) :=
  mapTwo Substitution.instantiate (mapOne headP (mapTwo (fold keyCode f) hl hp)) ht

def recover (safe : Safe f) (ctx : Proof Δ (envOk w g)) (arg : Proof Δ (expression w t))
    (p : Term n) (h : Proof Δ (.eq (drop d l) (cons x y))) :
    Row Δ w g (arrow (lookup false f t (cons x y) p) (lookup false f t l p)) := by
  let e := cons w (cons g (cons t (cons l p)))
  have r : Proof Δ (.eq e (cons w (cons g (cons t (cons l p))))) := .refl _
  have hw := first r
  have hg := first (second r)
  have ht := first (second (second r))
  have hl := first (second (second (second r)))
  have hp := second (second (second (second r)))
  have init : Proof Δ (inputs e) := .conjIntro
    ((mapTwo Context.valid hg hw).eqTrans ctx) ((mapTwo Expression.valid ht hw).eqTrans arg)
  have cell := (mapTwo Lists.drop (.refl d) hl).eqTrans h
  have live : Proof Δ (active d e) := Script.Scan.liveEq cell.symmEq (Script.Scan.nodeLive x y)
  have row := ((verify safe d e).impElim init).impElim live
  have eq := pairMove 3 (changeLookup f ht hp cell) (changeLookup f ht hp hl)
  exact ⟨_,row.eqTrans (mapTwo .nodeCode hw (mapTwo .nodeCode hg eq))⟩

def select (safe : Safe f) (ctx : Proof Δ (envOk w g)) (arg : Proof Δ (expression w t))
    (h : Proof Δ (.eq (drop d l) (cons x y)))
    (chosen : Row Δ w g (alternative false f t x y p)) :
    Row Δ w g (lookup false f t l p) := by
  have entry := (choose ctx (validChoice safe arg x y p) (validLookup safe arg y p)
    chosen).cast (splitEq false f t x y p).symmEq
  exact ⟨_,applyRow ctx (validLookup safe arg l p) (recover safe ctx arg p h).check entry.check⟩

end TimeTravelZF.Arithmetic.Certificate.AnswerCode.Route.Introduction
