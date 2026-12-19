import TimeTravelZF.BoundaryTISpecializeSubst
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)
open NumericBridge (frameOf)
open Source.Quote (num)
open Literal (numeral protect)
variable {w g : Term n}

variable {x i j : Term n} {xs ys : List (Term n)}

def cell (A : Signed.Formula) (k l : Nat) (xs : List (Term n)) (i g : Term n) :=
  let y := instanceAt A k l xs i
  unaryCell 9 (.binary .pairCode (principal A k l xs) (numeral i)) g (clashCell y (deniedCtx y g))

def accepts (A : Signed.Formula) (k l : Nat) (x g : Term n) :=
  let xs := saved k l x
  Formula.conj (.eq x (cell A k l xs (Literal.read x) g))
    (.conj (present g (tagTerm 8 (tagTerm 11 (principal A k l xs))))
      (present g (instanceAt A k l xs (Literal.read x))))

def gateCode (A : Signed.Formula) (k l : Nat) :=
  Test.code (accepts A k l (.var 0) (.var 1) (n := 2))

def detect (A : Signed.Formula) (k l : Nat) (x g : Term n) :
    Test.Reflects (Fin.cases x (Fin.cases g Fin.elim0)) (gateCode A k l) (accepts A k l x g) := by
  have free : QuantifierFree (accepts A k l (.var 0) (.var 1) (n := 2)) :=
    .conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))
  have ok := Test.correct (Fin.cases x (Fin.cases g Fin.elim0)) free
  have e : (accepts A k l (.var 0) (.var 1)).subst (Fin.cases x (Fin.cases g Fin.elim0)) =
      accepts A k l x g := by
    simp only [accepts,Literal.read,TreeScan.argument,tl,instr,fields,hd,cell,numeral,unaryCell,Stock.cellTerm,
      tagTerm,present,clashCell,deniedCtx,TreeScan.push,Formula.subst,Term.subst_binary,
      Term.subst_unary,Term.subst_one,Term.subst_zero,numberSubst,principal,instanceAt,formulaSubst,
      List.map_cons,savedSubst]
    rfl
  rw [e] at ok
  exact ok

def cellMap (A : Signed.Formula) (k l : Nat) (g : Term n) (h : Same Δ xs ys)
    (e : Proof Δ (.eq i j)) :
    Proof Δ (.eq (cell A k l xs i g) (cell A k l ys j g)) := by
  have y := (h.cons e).formEq 0 (schema A k l)
  have a := mapTwo .pairCode (h.formEq 1 (schema A k l)) (mapOne Literal.program e)
  have ctx := mapTwo .nodeCode (tagEq 8 y) (.refl g)
  have child := mapTwo .nodeCode
    (mapTwo .pairCode (.refl .zero) (mapTwo .pairCode (tagEq 0 y) ctx))
    (.refl (.binary .pairCode .zero .zero))
  exact mapTwo .nodeCode
    (mapTwo .pairCode (.refl .one) (mapTwo .pairCode (tagEq 9 a) (.refl g)))
    (mapTwo .pairCode child (.refl .zero))

def introduce (A : Signed.Formula) (k l : Nat) (len : 1+l+xs.length = k)
    (neg : Proof Δ (present g (tagTerm 8 (tagTerm 11 (principal A k l xs)))))
    (pos : Proof Δ (present g (instanceAt A k l xs i))) :
    Proof Δ (.eq (.binary (gateCode A k l) (cell A k l xs i g) g) .one) := by
  let y := instanceAt A k l xs i
  have a := cellArgument (Δ := Δ) .one 9 (.binary .pairCode (principal A k l xs) (numeral i)) g
    (clashCell y (deniedCtx y g)) .zero
  have e : Proof Δ (.eq (Literal.read (cell A k l xs i g)) i) :=
    (mapTwo numberAt (.refl .zero)
      ((mapOne .rightCode a).eqTrans (pairFields.right _ _))).eqTrans (Literal.atFrame i .zero)
  have h := readBack (x := cell A k l xs i g) A k l len
    ((mapOne .leftCode a).eqTrans (pairFields.left _ _))
  exact (detect A k l _ _).give (.conjIntro (cellMap A k l g h e).symmEq
    (.conjIntro ((mapTwo .contextMember (.refl g)
      (tagEq 8 (tagEq 11 (h.formEq 1 (schema A k l))))).eqTrans neg)
      ((mapTwo .contextMember (.refl g) ((h.cons e).formEq 0 (schema A k l))).eqTrans pos)))


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
