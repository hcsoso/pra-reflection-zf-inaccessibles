import TimeTravelZF.BookWalkLogic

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
namespace Walk
variable {f u v z : Term n} {ys : Fin 3 → Term n} {P Q : Program 3}
def run (src : Bool) : Program 2 :=
  (paramCourse (step src)).apply₂ (pairCode.apply₂ (.proj 0) (.proj 0)) .pairCode

def start (src : Bool) (a b : Term n) :
    Proof Δ (.eq (.binary (run src) a b) (entry src a a (Rename.key a b))) := by
  let ts : Fin 2 → Term n := Fin.cases a (Fin.cases b Fin.elim0)
  have i : Proof Δ (.eq (.app (.proj 0) ts) a) := .equation (.proj 0 ts)
  exact binaryComp (paramCourse (step src)) _ .pairCode ts
    (binaryComp .pairCode _ _ ts i i) (.refl _)

structure At (Δ : List (Formula n)) (r u : Term n) (d : Nat) (v : Term n) where
  depth : Proof Δ (.eq (Rename.depth u r) (.numeral d))
  param : Proof Δ (.eq (.unary .rightCode u) v)

def beginAt (a v : Term n) : At Δ a (Rename.key a v) 0 v :=
  ⟨(mapTwo .sub (pairFields.left _ _) (addZero a).symmEq).eqTrans (subBound _ _),
   pairFields.right _ _⟩

variable {src : Bool} {i : Nat}
def At.more (h : At Δ r u i v) (room : Rename.Room Δ a r u)
    (lt : Proof Δ (Internal.lower a (.unary .succ b))) :
    At Δ (.unary .pred r) u (i+1) v :=
  ⟨(room.deeper lt).eqTrans (mapOne .succ h.depth),h.param⟩

def At.apply (h : At Δ r u i v) (src : Bool) (a : Term n) :
    Proof Δ (.eq (result src a r u) (.binary (op src) a (request i v))) :=
  mapTwo (op src) (.refl _) (mapTwo .pairCode h.depth h.param)

def At.openTerm (h : At Δ r u i x) (w : Term n) (t : Num) :
    Proof Δ (.eq (result false (termLabel (i+1) w t) r u)
      (termLabel i (Env.extended true w x) t)) :=
  (h.apply false _).eqTrans (underBinder i x w t)

def At.closeTerm (h : At Δ r u i (Env.nums w)) (t : Num) :
    Proof Δ (.eq (result true (val (num t)) r u) (termLabel i w t)) :=
  h.apply true _

def change (src : Bool) (r u : Term n) (eq : Proof Δ (.eq a b)) :
    Proof Δ (.eq (entry src a r u) (entry src b r u)) :=
  mapTwo (paramCourse (step src)) (mapTwo .pairCode eq (.refl _)) (.refl _)
end Walk
end Partial
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
