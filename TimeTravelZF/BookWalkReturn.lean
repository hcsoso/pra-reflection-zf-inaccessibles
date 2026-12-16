import TimeTravelZF.BookWalkClose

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
def code (w a : Term n) := Term.binary (run true) a (Env.nums w)
def opened (a x : Term n) := Term.binary (run false) a x

def codeEq (w : Term n) (A : F) :
    Proof Δ (.eq (code w (val (form A))) (label w 0 A)) :=
  (start true _ _).eqTrans (closeFormula A (beginAt _ _) (Rename.initial _ _))

def openedEq (w x : Term n) (A : F) :
    Proof Δ (.eq (opened (label w 1 A) x) (label (Env.extended true w x) 0 A)) :=
  (start false _ _).eqTrans (openFormula A (beginAt _ _) (Rename.initial _ _))

def strip (j : Nat) {a b : Term n} (h : Proof Δ (.eq (tagTerm j a) (tagTerm j b))) :
    Proof Δ (.eq a b) :=
  (tailEq (.numeral j) a).symmEq.eqTrans
    ((mapOne .rightCode (mapOne .pred h)).eqTrans (tailEq _ _))

def openBoth {A B : F} (x : Term n)
    (link : Proof Δ (.eq (label w 0 (.exN A)) (label g 0 (.exN B)))) :
    Proof Δ (.eq (label (Env.extended true w x) 0 A) (label (Env.extended true g x) 0 B)) :=
  (openedEq w x A).symmEq.eqTrans
    ((mapTwo (run false) (strip 11 link) (.refl x)).eqTrans (openedEq g x B))

def returnBody {A B : F} (e : Num)
    (key : Proof Δ (.eq x (.binary numberAt w (val (num e)))))
    (link : Proof Δ (.eq (code w (val (form (.exN A)))) (code g (val (form (.exN B)))))) :
    Proof Δ (.eq (code w (val (form (A.instN e))))
      (code (Env.extended true g x) (val (form B)))) := by
  have l := (codeEq w (.exN A)).symmEq.eqTrans (link.eqTrans (codeEq g (.exN B)))
  exact (codeEq w _).eqTrans ((numberInstance A e key).eqTrans
    ((openBoth x l).eqTrans (codeEq _ _).symmEq))
end Walk
end Partial
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
