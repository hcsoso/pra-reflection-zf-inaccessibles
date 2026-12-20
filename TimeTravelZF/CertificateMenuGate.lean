import TimeTravelZF.CertificateMenuSaved

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MenuGate
open Program Stopping Coding PRLogic PRA Scan
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Transfer
open TreeScan TreeScan.Travel.Inputs
open Pattern (eval numeralEval)
open GroupCode (operation opEq)
open ScannerCode (fixedP fixedEq)
open GateCode (less lessEq select selectEq)
variable {n : Nat} {ρ : Fin n → Nat} {x y : Term n}

def statement (p y i g : Term 4) :=
  unaryCell 9 (.binary .pairCode p (Literal.numeral i)) g (clashCell y (deniedCtx y g))
def negated (p _ _ _ : Term 4) := tagTerm 8 (tagTerm 11 p)
def member (g a _ _ : Term 4) := Term.binary .contextMember g a

def constant (a : Term 2) : Term n := .numeral (term a)
theorem constantEq (a : Term 2) : eval ρ (constant a) = term a := numeralEval _ _

def equal (m : Nat) (x y : Term n) :=
  less x y (fixedP (constNat m 0))
    (less y x (fixedP (constNat m 0)) (fixedP (constNat m 1)))

theorem equalEq {m : Nat} {a b : Program m} (hx : eval ρ x = program a)
    (hy : eval ρ y = program b) : eval ρ (equal m x y) = program (equalP a b) :=
  lessEq hx hy (fixedEq _) (lessEq hy hx (fixedEq _) (fixedEq _))

def both (m : Nat) (x y : Term n) := select m x y (fixedP (constNat m 0))
theorem bothEq {m : Nat} {a b : Program m} (hx : eval ρ x = program a)
    (hy : eval ρ y = program b) : eval ρ (both m x y) = program (andP a b) :=
  selectEq hx hy (fixedEq _)

def testEq (x y : Term n) :=
  equal 2 (.unary CompileTerm.compiler x) (.unary CompileTerm.compiler y)

theorem testValue {a b : Term 2} (hx : eval ρ x = term a) (hy : eval ρ y = term b) :
    eval ρ (testEq x y) = program (Test.code (.eq a b)) :=
  equalEq (CompileTerm.applied _ hx) (CompileTerm.applied _ hy)

def holds (g a : Term n) := testEq (operation member g a g a) (constant .one)

theorem holdsEq {g a : Term 2} (hx : eval ρ x = term g) (hy : eval ρ y = term a) :
    eval ρ (holds x y) = program (Test.code (present g a)) := by
  apply testValue _ (constantEq .one)
  refine opEq hx hy hx hy ?_
  simp only [member,Term.subst_binary,Term.subst]
  rfl

def input : Term 2 := .var 0
def ctxArg : Term 2 := .var 1
def index := Literal.read input

def gate (p y : Term n) :=
  let g := constant ctxArg
  both 2 (testEq (constant input) (operation statement p y (constant index) g))
    (both 2 (holds g (operation negated p p p p)) (holds g y))

variable {A : Signed.Formula} {m l : Nat} {u a j : Term n}
theorem gateEq {xs : List (Term 2)} (hx : eval ρ x = term (Specialize.principal A m l xs))
    (hy : eval ρ y = term (Specialize.instanceAt A m l xs index))
    (h : xs = Specialize.saved m l input) :
    eval ρ (gate x y) = program (Specialize.gateCode A m l) := by
  subst xs
  have g : eval ρ (constant ctxArg) = term ctxArg := constantEq _
  have c : eval ρ (operation statement x y (constant index) (constant ctxArg)) =
      term (Specialize.cell A m l (Specialize.saved m l input) index ctxArg) := by
    refine opEq hx hy (constantEq _) g ?_
    simp only [statement,Specialize.cell,unaryCell,Literal.numeral,clashCell,deniedCtx,
      Stock.cellTerm,push,tagTerm,Term.subst_binary,Term.subst_unary,Term.subst_zero,
      Term.subst_one,Pattern.substNum,Term.subst]
    rfl
  have b : eval ρ (operation negated x x x x) =
      term (tagTerm 8 (tagTerm 11 (Specialize.principal A m l (Specialize.saved m l input)))) := by
    refine opEq hx hx hx hx ?_
    simp only [negated,tagTerm,Term.subst_binary,Pattern.substNum,Term.subst]
    rfl
  exact bothEq (testValue (constantEq input) c) (bothEq (holdsEq g b) (holdsEq g hy))

def rule (u a j : Term n) :=
  let s := MenuSaved.saved u j input
  let p := MenuFormula.principal u a j s
  let y := MenuFormula.instanceAt u a j s (constant index)
  PathCode.binary (gate p y) (fixedP current) (fixedP contextP)

theorem ruleEq (ok : A.arity ≤ m) (hu : eval ρ u = m) (ha : eval ρ a = A.code)
    (hj : eval ρ j = l) : eval ρ (rule u a j) = program (Specialize.rule A m l) := by
  have s := MenuSaved.savedEq hu hj input
  have len := MenuFormula.savedFit m l input
  have p := MenuFormula.principalEq ok len hu ha hj s
  have y := MenuFormula.instanceEq ok len hu ha hj s (constantEq index)
  exact PathCode.binaryEq (gateEq p y rfl) (fixedEq current) (fixedEq contextP)

end TimeTravelZF.Arithmetic.Certificate.MenuGate
