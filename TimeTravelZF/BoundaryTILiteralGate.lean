import TimeTravelZF.BoundaryTILiteralCompile
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Literal
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)

def read (x : Term n) := Term.binary numberAt .zero (.unary .rightCode (argument x))

def cell (A : F) (i g : Term n) :=
  let y := Term.unary (bodyCode A) i
  unaryCell 9 (.binary .pairCode (val (form A)) (numeral i)) g (clashCell y (deniedCtx y g))

def readCell (A : F) (i g : Term n) : Proof Δ (.eq (read (cell A i g)) i) := by
  have a := cellArgument (Δ := Δ) .one 9 (.binary .pairCode (val (form A)) (numeral i)) g
    (clashCell (.unary (bodyCode A) i) (deniedCtx (.unary (bodyCode A) i) g)) .zero
  exact (mapTwo numberAt (.refl .zero)
    ((mapOne .rightCode a).eqTrans (pairFields.right _ _))).eqTrans (atFrame i .zero)

def accepts (A : F) (x g : Term n) :=
  Formula.conj (.eq x (cell A (read x) g))
    (.conj (present g (tagTerm 8 (tagTerm 11 (val (form A)))))
      (present g (.unary (bodyCode A) (read x))))

def gateCode (A : F) := Test.code (accepts A (.var 0) (.var 1) (n := 2))

def detect (A : F) (x g : Term n) :
    Test.Reflects (Fin.cases x (Fin.cases g Fin.elim0)) (gateCode A) (accepts A x g) := by
  have free : QuantifierFree (accepts A (.var 0) (.var 1) (n := 2)) :=
    .conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))
  have ok := Test.correct (Fin.cases x (Fin.cases g Fin.elim0)) free
  have e : (accepts A (.var 0) (.var 1)).subst (Fin.cases x (Fin.cases g Fin.elim0)) =
      accepts A x g := by
    simp only [accepts,read,argument,tl,instr,fields,hd,cell,numeral,unaryCell,Stock.cellTerm,
      tagTerm,present,clashCell,deniedCtx,TreeScan.push,val,Formula.subst,Term.subst_binary,
      Term.subst_unary,Term.subst_one,Term.subst_zero,numberSubst]
    rfl
  rw [e] at ok
  exact ok

def cellMap {i j : Term n} (A : F) (g : Term n) (e : Proof Δ (.eq i j)) :
    Proof Δ (.eq (cell A i g) (cell A j g)) := by
  have y := mapOne (bodyCode A) e
  have a := mapTwo .pairCode (.refl (val (form A))) (mapOne program e)
  have ctx := mapTwo .nodeCode (mapTwo .nodeCode (.refl (.numeral 8)) y) (.refl g)
  have child := mapTwo .nodeCode
    (mapTwo .pairCode (.refl .zero) (mapTwo .pairCode (mapTwo .nodeCode (.refl (.numeral 0)) y) ctx))
    (.refl (.binary .pairCode .zero .zero))
  exact mapTwo .nodeCode
    (mapTwo .pairCode (.refl .one) (mapTwo .pairCode (mapTwo .nodeCode (.refl (.numeral 9)) a) (.refl g)))
    (mapTwo .pairCode child (.refl .zero))

def introduce {i g : Term n} (A : F)
    (neg : Proof Δ (present g (tagTerm 8 (tagTerm 11 (val (form A))))))
    (pos : Proof Δ (present g (.unary (bodyCode A) i))) :
    Proof Δ (.eq (.binary (gateCode A) (cell A i g) g) .one) := by
  have e := readCell (Δ := Δ) A i g
  exact (detect A _ _).give (.conjIntro (cellMap A g e.symmEq)
    (.conjIntro neg ((mapTwo .contextMember (.refl g) (mapOne (bodyCode A) e)).eqTrans pos)))

end TimeTravelZF.Inaccessible.Induction.Transfer.Literal
