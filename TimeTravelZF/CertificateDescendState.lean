import TimeTravelZF.CertificateDescendRoute

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Descend
open Program Stopping Coding PRLogic
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open ArithTransfer Rows
open Source.Quote (addr)
open Traversal (Rules)
open Aux.Union (tail)
variable {n m k : Nat} {Γ : Ctx} {A B : Signed.Formula} {f : Rules}
open Scan (cons)
open Scan.MP (fstNode sndNode)
open TreeScan.Travel.Inputs
open TupleCode (call first rest firstEval restEval predEval binaryEval)
open Pattern (eval consEval numeralEval)
open Traversal (choose select)
variable {d : Bool} {ρ : Fin n → Nat} {x y z : Term n} {s a b : Nat}
open AddressCode (ctxCode extend one oneEq quoted quotedValue cell cellEq label labelEq pairEq unpack unpackEq)
variable {C D : F} {u v : Tree} {w l r : Term n}

def flag (x : Term n) := first (rest x)
def widthAt (x : Term n) := first (rest (rest x))
def localCtx (x : Term n) := rest (rest (rest x))
def arg (x : Term n) := rest (first x)
def lhs (x : Term n) := Term.unary .leftCode (arg x)
def rhs (x : Term n) := Term.unary .rightCode (arg x)
def reverseFlag (x : Term n) := choose (flag x) .one .zero
def view (i k a : Term n) := choose i (.binary AuxCode.matrix k a) (.binary AuxCode.signed a .zero)
def pos (x a : Term n) := view (flag x) (widthAt x) a
def opp (x a : Term n) := view (reverseFlag x) (widthAt x) a
def deny (x : Term n) := cons (.numeral 8) x
def frame (a i k g : Term n) := cons a (cons i (cons k g))

theorem flagEq (h : eval ρ x = state d k A Γ) : eval ρ (flag x) = d.toNat := by
  rw [flag,firstEval,restEval,h,state,sndNode,fstNode]
theorem widthEq (h : eval ρ x = state d k A Γ) : eval ρ (widthAt x) = k := by
  rw [widthAt,firstEval,restEval,restEval,h,state,sndNode,sndNode,fstNode]
theorem ctxEq (h : eval ρ x = state d k A Γ) : eval ρ (localCtx x) = ctxCode Γ := by
  rw [localCtx,restEval,restEval,restEval,h,state,sndNode,sndNode,sndNode]
theorem reverseEq (h : eval ρ x = state d k A Γ) :
    eval ρ (reverseFlag x) = (!d).toNat := by
  rw [reverseFlag,Traversal.select,flagEq h,Traversal.one,Traversal.zero]
  cases d <;> rfl

theorem argNeg (h : eval ρ x = state d k (.neg A) Γ) : eval ρ (arg x) = A.code := by
  rw [arg,restEval,firstEval,h,state,fstNode,Signed.Formula.code,sndNode]
theorem argEx (h : eval ρ x = state d k (.ex A) Γ) : eval ρ (arg x) = A.code := by
  rw [arg,restEval,firstEval,h,state,fstNode,Signed.Formula.code,sndNode]
theorem argConj (h : eval ρ x = state d k (.conj A B) Γ) :
    eval ρ (arg x) = Coding.pair A.code B.code := by
  rw [arg,restEval,firstEval,h,state,fstNode,Signed.Formula.code,sndNode]
theorem lhsEq (h : eval ρ x = state d k (.conj A B) Γ) :
    eval ρ (lhs x) = A.code := by
  rw [lhs,GroupCode.unaryEval,TupleCode.call,eval_leftCode,argConj h,unpair_pair]
theorem rhsEq (h : eval ρ x = state d k (.conj A B) Γ) :
    eval ρ (rhs x) = B.code := by
  rw [rhs,GroupCode.unaryEval,TupleCode.call,eval_rightCode,argConj h,unpair_pair]

theorem viewEq (i : eval ρ x = d.toNat) (j : eval ρ y = k) (h : eval ρ z = A.code) :
    eval ρ (view x y z) = formulaCode (side d k A) := by
  rw [view,Traversal.select,i,binaryEval,binaryEval,h,j,Traversal.zero]
  cases d
  · rw [ite_eq_left (show false.toNat = 0 by rfl),AuxCode.matrix,app₁,ArithmeticTranslation.eval_bodyAt _ eval_valuePair,
      Source.eval_render]
    rfl
  · rw [ite_eq_right (by decide)]
    exact AuxCode.signedEq A

theorem posEq (h : eval ρ x = state d k A Γ) (e : eval ρ y = B.code) :
    eval ρ (pos x y) = formulaCode (side d k B) := viewEq (flagEq h) (widthEq h) e
theorem oppEq (h : eval ρ x = state d k A Γ) (e : eval ρ y = B.code) :
    eval ρ (opp x y) = formulaCode (side (!d) k B) := viewEq (reverseEq h) (widthEq h) e
theorem denyEq (h : eval ρ x = formulaCode C) : eval ρ (deny x) = formulaCode C.neg := by
  rw [deny,consEval,numeralEval,h]; rfl
theorem frameEq (h : eval ρ x = A.code) (i : eval ρ y = d.toNat)
    (j : eval ρ z = k) (g : eval ρ w = ctxCode Γ) :
    eval ρ (frame x y z w) = state d k A Γ := by
  rw [frame,consEval,consEval,consEval,h,i,j,g]; rfl

def nextNeg (x : Term n) := frame (arg x) (reverseFlag x) (widthAt x)
  (cons (opp x (arg x)) (localCtx x))
def expanded (x : Term n) := cons (pos x (lhs x)) (cons (pos x (rhs x)) (localCtx x))
def nextConj (x a : Term n) := frame a (flag x) (widthAt x)
  (cons (deny (opp x a)) (expanded x))

theorem nextNegEq (h : eval ρ x = state d k (.neg A) Γ) :
    eval ρ (nextNeg x) = state (!d) k A (side (!d) k A :: Γ) :=
  frameEq (argNeg h) (reverseEq h) (widthEq h) (extend (oppEq h (argNeg h)) (ctxEq h))
theorem expandedEq (h : eval ρ x = state d k (.conj A B) Γ) :
    eval ρ (expanded x) = ctxCode (opened d k A B Γ) :=
  extend (posEq h (lhsEq h)) (extend (posEq h (rhsEq h)) (ctxEq h))
theorem nextConjEq {E : Signed.Formula} (h : eval ρ x = state d k (.conj A B) Γ)
    (e : eval ρ y = E.code) :
    eval ρ (nextConj x y) = state d k E ((side (!d) k E).neg :: opened d k A B Γ) :=
  frameEq e (flagEq h) (widthEq h) (extend (denyEq (oppEq h e)) (expandedEq h))

end TimeTravelZF.Arithmetic.Certificate.Descend