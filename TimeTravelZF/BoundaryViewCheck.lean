import TimeTravelZF.BoundaryViews
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}
namespace View
open Script.Scan TreeScan Target
open Source (cell)
variable {d r x y j g k m c u v : Term n}

def projectState (op : Program 2) (z : Program 3) : Program 3 :=
  let data := pred.apply₁ z
  let nil := constNat 3 0
  pairCode.apply₂ ((Lists.transform op).apply₂ (leftCode.apply₁ data) nil)
    (op.apply₂ (rightCode.apply₁ data) nil)

def check : Program 3 := equalP (projectState old (.proj 1)) (projectState new (.proj 2))

def projected (op : Program 2) (p x : Term n) :=
  pair (Travel.mapped op p .zero) (.binary op x .zero)

def projectEq {xs : Fin 3 → Term n} {z : Program 3} (op : Program 2)
    (e : Proof Δ (.eq (.app z xs) (.unary .succ (pair p x)))) :
    Proof Δ (.eq (.app (projectState op z) xs) (projected op p x)) := by
  have state := (unaryComp .pred _ xs e).eqTrans (predSucc _)
  have nil := numeralEquation (Δ := Δ) xs 0
  exact binaryComp .pairCode _ _ xs
    (binaryComp (Lists.transform op) _ _ xs (Target.left state) nil)
    (binaryComp op _ _ xs (Target.right state) nil)

def accept (N : Term n) (past : Proof Δ (pages p t)) (live : Proof Δ (same x y)) :
    Proof Δ (.eq (.ternary check N (.unary .succ (pair p x)) (.unary .succ (pair t y))) .one) := by
  let xs : Fin 3 → Term n := Fin.cases N (Fin.cases (.unary .succ (pair p x))
    (Fin.cases (.unary .succ (pair t y)) Fin.elim0))
  have l : Proof Δ (.eq (.app (.proj 1) xs) (.unary .succ (pair p x))) := .equation (.proj 1 xs)
  have r : Proof Δ (.eq (.app (.proj 2) xs) (.unary .succ (pair t y))) := .equation (.proj 2 xs)
  exact Orient.equalYes ((projectEq old l).eqTrans (mapTwo .pairCode past live)) (projectEq new r)

def read (h : Proof Δ (.eq (.ternary check N (.unary .succ (pair p x))
    (.unary .succ (pair t y))) .one)) : Proof Δ (pages p t) × Proof Δ (same x y) := by
  let xs : Fin 3 → Term n := Fin.cases N (Fin.cases (.unary .succ (pair p x))
    (Fin.cases (.unary .succ (pair t y)) Fin.elim0))
  have l : Proof Δ (.eq (.app (.proj 1) xs) (.unary .succ (pair p x))) := .equation (.proj 1 xs)
  have r : Proof Δ (.eq (.app (.proj 2) xs) (.unary .succ (pair t y))) := .equation (.proj 2 xs)
  have eq : Proof Δ (.eq (projected old p x) (projected new t y)) := by
    refine .impElim (.peirce (B := .falsum)) (.impIntro ?_)
    let P := (Formula.eq (projected old p x) (projected new t y)).neg
    exact .absurd (.impElim (Orient.equalNo (PRA.under P (projectEq old l)) (PRA.under P (projectEq new r))
      (.logical (.premise .zero))) (PRA.under P h))
  exact ⟨((pairFields.left _ _).symmEq.eqTrans (mapOne .leftCode eq)).eqTrans (pairFields.left _ _),
    ((pairFields.right _ _).symmEq.eqTrans (mapOne .rightCode eq)).eqTrans (pairFields.right _ _)⟩

def emptyPages : Proof Δ (pages .zero .zero) :=
  (Travel.mappedNil old _).eqTrans (Travel.mappedNil new _).symmEq

def addPage (now : Proof Δ (same x y)) (past : Proof Δ (pages p t)) :
    Proof Δ (pages (cell x p) (cell y t)) :=
  (Travel.mappedCons old _ _ _).eqTrans ((mapTwo .nodeCode now past).eqTrans
    (Travel.mappedCons new _ _ _).symmEq)

def firstDot (N : Term n) : Proof Δ (.eq (raised (cell (Source.dot0 N) .zero)) (firstList N)) :=
  (Travel.mappedCons liftDot _ _ _).eqTrans
    (mapTwo .nodeCode (liftEq _ _ _ _) (Travel.mappedNil _ _))

def twoDots (N : Term n) :
    Proof Δ (.eq (raised (cell (Source.dot0 N) (cell (Source.dot1 N) .zero)))
      (cell (initialDot N) (cell (nextDot N) .zero))) :=
  (Travel.mappedCons liftDot _ _ _).eqTrans (mapTwo .nodeCode (liftEq _ _ _ _)
    ((Travel.mappedCons liftDot _ _ _).eqTrans (mapTwo .nodeCode (liftEq _ _ _ _) (Travel.mappedNil _ _))))

def pageZero (N : Term n) : Proof Δ (same (Source.page0 N) (emptyBody N)) :=
  sameOf _ _ (Travel.mappedNil liftDot _) (.refl _)

def pageOne (N : Term n) : Proof Δ (same (Source.page1 N) (firstClosed N)) :=
  sameOf _ _ (firstDot N) Small.oneVertex.symmEq

def current (N : Term n) : Proof Δ (same (Source.now N) (secondClosed N)) :=
  sameOf _ _ (twoDots N) Small.twoVertices.symmEq

def initial (N : Term n) : Proof Δ (seedCheck check N) :=
  (mapThree check (.refl N) (.refl (.unary .succ (Source.initial N))) (mapOne .succ (normalEq N))).eqTrans
    (accept N (addPage (pageZero N) (addPage (pageOne N) emptyPages)) (current N))

def initialLink (N : Term n) :
    Proof Δ (linked check N (boards.pairing.first N) (boards.beginAt N)) :=
  startOfSeed (initial N)
end View

end TimeTravelZF.Inaccessible.Deduction
