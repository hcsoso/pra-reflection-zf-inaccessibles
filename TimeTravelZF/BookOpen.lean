import TimeTravelZF.BookProtect

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Partial
open Source.Quote Library.Encode
variable {w a b c d : Term n} {k : Nat} {xs : Fin k → Term n} {p q : Program k}
theorem fillInc (d : Nat) (v : Term n) (t : E n) :
    fill d v (inc t) = inc (fill d v t) := by cases t <;> rfl
theorem fillCombine (d : Nat) (v : Term n) (m : Bool) (t u : E n) :
    fill d v (combine m t u) = combine m (fill d v t) (fill d v u) := by
  cases t <;> cases u <;> rfl

theorem fillRead (d : Nat) (v : Term n) (ν : Nat → E n) (t : Num) :
    fill d v (read ν t) = read (fill d v ∘ ν) t := by
  induction t with
  | var | zero => rfl
  | _ => simp only [read,fillInc,fillCombine, *]

variable {t u t' u' : E n}
def incCongr (h : Proof Δ (.eq (encode t) (encode u))) :
    Proof Δ (.eq (encode (inc t)) (encode (inc u))) := by
  let ys : Fin 1 → Term n := Fin.cases (encode t) Fin.elim0
  have e : Proof Δ (.eq (.app (.proj 0) ys) (encode t)) := .equation (.proj 0 ys)
  exact (incEq e).symmEq.eqTrans (incEq (e.eqTrans h))

def combineCongr (m : Bool) (h : Proof Δ (.eq (encode t) (encode u)))
    (k : Proof Δ (.eq (encode t') (encode u'))) :
    Proof Δ (.eq (encode (combine m t t')) (encode (combine m u u'))) := by
  let ys : Fin 2 → Term n := Fin.cases (encode t) (Fin.cases (encode t') Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) ys) (encode t)) := .equation (.proj 0 ys)
  have f : Proof Δ (.eq (.app (.proj 1) ys) (encode t')) := .equation (.proj 1 ys)
  exact (combineEq m e f).symmEq.eqTrans (combineEq m (e.eqTrans h) (f.eqTrans k))

def readCongr {ν μ : Nat → E n} (t : Num)
    (same : ∀ i, Proof Δ (.eq (encode (ν i)) (encode (μ i)))) :
    Proof Δ (.eq (encode (read ν t)) (encode (read μ t))) := by
  match t with
  | .var i => exact same i
  | .zero => exact .refl _
  | .succ a => exact incCongr (readCongr a same)
  | .add a b => exact combineCongr false (readCongr a same) (readCongr b same)
  | .mul a b => exact combineCongr true (readCongr a same) (readCongr b same)
termination_by structural t

def openSlot (d : Nat) (v ns : Term n) (i : Nat) :
    Proof Δ (.eq (encode (fill d v (atDepth (d+1) ns i)))
      (encode (atDepth d (push v ns) i))) := by
  by_cases lt : i < d
  · simp only [atDepth,ite_eq_left lt,ite_eq_left (show i < d+1 by omega),fill,ite_eq_right (Nat.ne_of_lt lt)]
    exact .refl _
  by_cases eq : i = d
  · subst i
    simp only [atDepth,ite_eq_left (Nat.lt_succ_self d),fill,ite_eq_right lt,Nat.sub_self]
    exact mapTwo .nodeCode (.refl _) (Env.first _ _).symmEq
  · have no : ¬i < d+1 := by omega
    have sub : i-d = (i-(d+1))+1 := by omega
    simp only [atDepth,ite_eq_right no,ite_eq_right lt,fill,sub]
    exact mapTwo .nodeCode (.refl _) (Env.next _ _ _).symmEq

def openRead (d : Nat) (v ns : Term n) (t : Num) :
    Proof Δ (.eq (.binary fillCode (.binary closeCode (val (num t)) (request (d+1) ns)) (request d v))
      (.binary closeCode (val (num t)) (request d (push v ns)))) := by
  refine (mapTwo fillCode (closeEq _ _ _) (.refl _)).eqTrans ((fillEq _ _ _).eqTrans ?_)
  rw [fillRead]
  exact (readCongr t (ν := fill d v ∘ atDepth (d+1) ns) (μ := atDepth d (push v ns))
    (openSlot d v ns)).eqTrans (closeEq _ _ _).symmEq
end Partial
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
