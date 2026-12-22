import TimeTravelZF.CertificateStoreReady

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

namespace Matching
open Template (Row)
open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p j k : Term n}
set_option maxHeartbeats 1500000


open TreeScan
open Path.ArithmeticRead (directValid)
open Path (fromEnv packed component componentOk)
open AnswerCode.Route.Service (numeralStep)
variable {t z f : Term n}


namespace Reset

def frame (f a : Term n) := Env.packed a a a (.binary .pairCode a (Env.nums f))

def sameNumbers (f a : Term n) : Proof Δ (.eq (Env.nums (frame f a)) (Env.nums f)) :=
  (Env.unpack (Δ := Δ) (w := frame f a) (kind := a) (key := a) (data := a)
    (reps := a) (numbers := Env.nums f) (.refl _)).conjRight

def reset (f a : Term n) := Path.packed a (Path.packed a (Path.packed a (Path.packed a (numbers f))))

def resetOk (hf : Proof Δ (expression w f)) (ha : Proof Δ (expression w a)) :
    Proof Δ (expression w (reset f a)) :=
  appTwo .pairCode ha (appTwo .pairCode ha (appTwo .pairCode ha
    (appTwo .pairCode ha (numbersOk hf))))

def readLaw : Proof (n := 4) []
    (.imp (.eq (Env.get (Env.nums (.var 0)) (.var 2)) (.var 3))
      (.eq (Env.get (Env.nums (frame (.var 0) (.var 1))) (.var 2)) (.var 3))) :=
  .impIntro ((Env.readMap (sameNumbers _ _) _).eqTrans (.logical (.premise .zero)))

def readRow (ctx : Proof Δ (envOk w g))
    (hf : Proof Δ (expression w f)) (ha : Proof Δ (expression w a))
    (ht : Proof Δ (expression w t))
    (h : Row Δ w g (equals (lookup i (numbers f)) t)) :
    Row Δ w g (equals (lookup i (numbers (reset f a))) t) := by
  let ts : Fin 4 → Term n := Fin.cases f (Fin.cases a (Fin.cases (.unary Target.numerals i)
    (Fin.cases t Fin.elim0)))
  have v : ∀ j, Proof Δ (expression w (ts j)) :=
    fun j => Fin.cases hf (Fin.cases ha (Fin.cases (numeralOk w i)
      (Fin.cases ht (fun k => Fin.elim0 k)))) j
  have r := Template.Standard.applyFixed (directValid v) (fromEnv ctx) readLaw
  exact ⟨_,applyRow ctx (equalsOk (lookupOk i (resetOk hf ha)) ht) r.check h.check⟩

def target (f y a i : Term n) := linksAt (numbers (reset f a)) y i

def input (w g f y a k p : Term n) :=
  Formula.conj (envOk w g) (.conj (expression w f) (.conj (expression w y)
    (.conj (expression w a) (checked p w g (linksAt (numbers f) y k)))))
def additional (j q w g f y a k p : Term n) :=
  Formula.conj (input w g f y a k p)
    (.conj (lower k (.unary .succ j)) (checked q w g (target f y a j)))


def beginRow (h : Proof Δ (input w g f y a k p)) :
    Row Δ w g (target f y a .zero) :=
  Rebuild.nilRow h.conjLeft _ _

def nextRow {q : Term n} (h : Proof Δ (additional j q w g f y a k p)) :
    Row Δ w g (target f y a (.unary .succ j)) := by
  have ctx := h.conjLeft.conjLeft
  have hf := h.conjLeft.conjRight.conjLeft
  have hy := h.conjLeft.conjRight.conjRight.conjLeft
  have ha := h.conjLeft.conjRight.conjRight.conjRight.conjLeft
  let r : Row Δ w g (linksAt (numbers f) y k) :=
    ⟨p,h.conjLeft.conjRight.conjRight.conjRight.conjRight⟩
  let old := select (ready hf hy) ctx r h.conjRight.conjLeft
  exact Rebuild.join ctx (ready (resetOk hf ha) hy)
    (readRow ctx hf ha (componentOk j hy) old) ⟨q,h.conjRight.conjRight⟩

end Reset
end Matching
end TimeTravelZF.Arithmetic.Certificate.ClaimCode