import TimeTravelZF.BoundaryBoards
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

open Script.Scan
namespace Target

def pair (x y : Term n) := Term.binary .pairCode x y

def board (p d g m c j : Term n) := pair p (pair d (pair g (pair m (pair c j))))

def blank (c : Term n) := board .zero .zero (pair .zero .zero) .zero c .zero

def init (N : Term n) :
    Proof Δ (.eq (.unary (Machine.init 0) N) (blank N)) := by
  let xs : Fin 1 → Term n := Fin.cases N Fin.elim0
  have z := numeralEquation (Δ := Δ) xs 0
  have g := binaryComp .pairCode _ _ xs z z
  have c := binaryComp .pairCode (.proj 0) _ xs (.equation (.proj 0 xs)) z
  exact binaryComp .pairCode _ _ xs z (binaryComp .pairCode _ _ xs z
    (binaryComp .pairCode _ _ xs g (binaryComp .pairCode _ _ xs z c)))

def left {k : Nat} {xs : Fin k → Term n} {f : Program k} {x y : Term n}
    (e : Proof Δ (.eq (.app f xs) (pair x y))) :
    Proof Δ (.eq (.app (leftCode.apply₁ f) xs) x) :=
  (unaryComp .leftCode _ xs e).eqTrans (pairFields.left _ _)

def right {k : Nat} {xs : Fin k → Term n} {f : Program k} {x y : Term n}
    (e : Proof Δ (.eq (.app f xs) (pair x y))) :
    Proof Δ (.eq (.app (rightCode.apply₁ f) xs) y) :=
  (unaryComp .rightCode _ xs e).eqTrans (pairFields.right _ _)

def charge (f : Program 2) (N p d g m c j a : Term n)
    (nz : Proof Δ (nonzeroTerm a)) :
    Proof Δ (.eq (.ternary (Machine.charge f) N (board p d g m (.unary .succ c) j) a)
      (.unary Machine.extract (.binary f a (pair N (board p d g m c j))))) := by
  let x := board p d g m (.unary .succ c) j
  let xs : Fin 3 → Term n := Fin.cases N (Fin.cases x (Fin.cases a Fin.elim0))
  have e : Proof Δ (.eq (.app (.proj 1) xs) (board p d g m (.unary .succ c) j)) :=
    .equation (.proj 1 xs)
  have h := right e
  have graph := right h
  have rest := right graph
  have ctl := right rest
  have ctr := left ctl
  have pay := (unaryComp .pred _ xs ctr).eqTrans (predSucc c)
  have out := binaryComp .pairCode _ _ xs pay (right ctl)
  have marks := binaryComp .pairCode _ _ xs (left rest) out
  have body := binaryComp .pairCode _ _ xs (left h) (binaryComp .pairCode _ _ xs (left graph) marks)
  have debit := binaryComp .pairCode _ _ xs (left e) body
  have data := binaryComp .pairCode (.proj 0) _ xs (.equation (.proj 0 xs)) debit
  have arg : Proof Δ (.eq (.app Machine.arg xs) a) := .equation (.proj 2 xs)
  exact takeSucc Machine.counter _ _ xs ctr
    (takeSucc Machine.arg _ _ xs (i := .unary .pred a) (arg.eqTrans (.impElim (zeroCases _) nz))
      (unaryComp Machine.extract _ xs (binaryComp f _ _ xs arg data)))

def seedCharge (N : Term n) :
    Proof Δ (.eq (boards.beginAt N)
      (.unary Machine.extract (.binary (Machine.batchFold 0) twoRoofs
        (pair (.unary .succ N) (blank N))))) := by
  have e := (predSucc (Δ := Δ) (.unary (Machine.init 0) (.unary .succ N))).eqTrans
    (init (.unary .succ N))
  exact (mapThree (Machine.drawCode 0) (.refl (.unary .succ N)) e (.refl twoRoofs)).eqTrans
    (charge _ _ _ _ _ _ _ _ _ (nodeLive _ _))

end Target

end TimeTravelZF.Inaccessible.Deduction
