import TimeTravelZF.MinimumDispatch
import TimeTravelZF.Reflection

/-! Open PRA proofs for writing a minimum instruction and unpacking its
saved inputs. The arguments are arbitrary terms in the ambient context. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic PRLogic PRA

variable {n k : Nat} {Δ : List (Formula n)}

def unaryComp (f : Program 1) (p : Program k) (args : Fin k → Term n)
    {a : Term n} (ha : Proof Δ (.eq (.app p args) a)) :
    Proof Δ (.eq (.app (f.apply₁ p) args) (.unary f a)) := by
  let ps : Arguments k 1 := .cons p .nil
  refine Proof.replaceArgs (f := f) (xs := argumentTerms args ps)
    (ys := Fin.cases a Fin.elim0) (.equation (.comp _ ps args)) ?_
  intro j
  refine Fin.cases ?_ (fun k => Fin.elim0 k) j
  exact ha

def numeralEquation (args : Fin k → Term n) (i : Nat) :
    Proof Δ (.eq (.app (Program.constNat k i) args) (.numeral i)) := by
  induction i with
  | zero => exact .equation (.zero args)
  | succ i ih => exact unaryComp .succ (Program.constNat k i) args ih

def ternaryComp (f : Program 3) (p q r : Program k) (args : Fin k → Term n)
    {a b c : Term n} (ha : Proof Δ (.eq (.app p args) a))
    (hb : Proof Δ (.eq (.app q args) b)) (hc : Proof Δ (.eq (.app r args) c)) :
    Proof Δ (.eq (.app (f.apply₃ p q r) args) (.ternary f a b c)) := by
  let ps : Arguments k 3 := .cons p (.cons q (.cons r .nil))
  refine Proof.replaceArgs (f := f) (xs := argumentTerms args ps)
    (ys := Fin.cases a (Fin.cases b (Fin.cases c Fin.elim0))) (.equation (.comp _ ps args)) ?_
  intro j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k))) j
  · exact ha
  · exact hb
  · exact hc

namespace MinPlan

def encodeEquation (op p d : Term n) :
    Proof Δ (.eq (.ternary encode op p d)
      (.binary .nodeCode (.numeral 26) (.binary .pairCode op (.binary .pairCode p d)))) := by
  let args : Fin 3 → Term n := Fin.cases op (Fin.cases p (Fin.cases d Fin.elim0))
  let keys : Program 3 := Program.pairCode.apply₂ (.proj 1) (.proj 2)
  refine binaryComp .nodeCode (Program.constNat 3 26)
    (Program.pairCode.apply₂ (.proj 0) keys) args (numeralEquation args 26) ?_
  refine binaryComp .pairCode (.proj 0) keys args (.equation (.proj 0 args)) ?_
  exact binaryComp .pairCode (.proj 1) (.proj 2) args
    (.equation (.proj 1 args)) (.equation (.proj 2 args))

def joinEquation (read exec : Program 3) (a b c : Term n) :
    Proof Δ (.eq (.ternary (joinInputs read exec) a b c)
      (.ternary exec a (.unary .leftCode (.ternary read a b c))
        (.unary .rightCode (.ternary read a b c)))) := by
  let args : Fin 3 → Term n := Fin.cases a (Fin.cases b (Fin.cases c Fin.elim0))
  refine ternaryComp exec (.proj 0) (Program.leftCode.apply₁ read)
    (Program.rightCode.apply₁ read) args (.equation (.proj 0 args)) ?_ ?_
  · exact unaryComp .leftCode read args (.refl _)
  · exact unaryComp .rightCode read args (.refl _)

end MinPlan
end TimeTravelZF.Aux.Replay.Numeric
