import TimeTravelZF.CertificateRowProgram
import TimeTravelZF.CertificateMatchingExtend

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

namespace Rebuild

def target (f y a i : Term n) := linksAt (numbers (extend f a)) (packed a y) (.unary .succ i)
def input (w g f y a k p : Term n) :=
  Formula.conj (envOk w g) (.conj (expression w f) (.conj (expression w y)
    (.conj (expression w a) (checked p w g (linksAt (numbers f) y k)))))
def additional (j q w g f y a k p : Term n) :=
  Formula.conj (input w g f y a k p)
    (.conj (lower k (.unary .succ j)) (checked q w g (target f y a j)))

def nilRow (ctx : Proof Δ (envOk w g)) (x y : Term n) :
    Row Δ w g (linksAt x y .zero) := by
  let t := Base.Equations.literal
  have e := (empty (Δ := Δ) x y).eqTrans ((nodeNumeral 1 (node t t)).eqTrans
    (mapTwo .nodeCode (.refl _) (nodeNumeral _ _)))
  exact Row.cast ⟨_,reflRow ctx (literalOk _)⟩ e.symmEq

def join (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (args w x y))
    (l : Row Δ w g (entry i x y)) (r : Row Δ w g (linksAt x y i)) :
    Row Δ w g (linksAt x y (.unary .succ i)) :=
  Row.cast ⟨_,pairRow ctx (entryOk i ok) (linksOk i ok) l.check r.check⟩
    (unfoldLinks i x y).symmEq

def beginRow (h : Proof Δ (input w g f y a k p)) :
    Row Δ w g (target f y a .zero) := by
  have ctx := h.conjLeft
  have hf := h.conjRight.conjLeft
  have hy := h.conjRight.conjRight.conjLeft
  have ha := h.conjRight.conjRight.conjRight.conjLeft
  exact join ctx (extended hf hy ha) (head ctx hf hy ha) (nilRow ctx _ _)

def nextRow {q : Term n} (h : Proof Δ (additional j q w g f y a k p)) :
    Row Δ w g (target f y a (.unary .succ j)) := by
  have ctx := h.conjLeft.conjLeft
  have hf := h.conjLeft.conjRight.conjLeft
  have hy := h.conjLeft.conjRight.conjRight.conjLeft
  have ha := h.conjLeft.conjRight.conjRight.conjRight.conjLeft
  let r : Row Δ w g (linksAt (numbers f) y k) :=
    ⟨p,h.conjLeft.conjRight.conjRight.conjRight.conjRight⟩
  exact join ctx (extended hf hy ha) (readOld ctx hf hy ha r h.conjRight.conjLeft)
    ⟨q,h.conjRight.conjRight⟩

end Rebuild

end Matching
end TimeTravelZF.Arithmetic.Certificate.ClaimCode