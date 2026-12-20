import TimeTravelZF.CertificateDescendState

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

def combineNeg (x l : Term n) := one 5 (quoted (opp x (arg x))) (localCtx x) l
def fork (a b g l r : Term n) :=
  cell 2 (label 4 (AddressCode.pair (quoted a) (quoted b))) g l r
def combineConj (x l r : Term n) :=
  unpack (pos x (lhs x)) (pos x (rhs x)) (localCtx x)
    (fork (opp x (lhs x)) (opp x (rhs x)) (expanded x) l r)

theorem combineNegEq (h : eval ρ x = state d k (.neg A) Γ)
    (e : eval ρ l = program (addr u (side (!d) k A :: Γ))) :
    eval ρ (combineNeg x l) = program (addr (.doubleNeg (side (!d) k A) u) Γ) :=
  oneEq 5 (quotedValue (oppEq h (argNeg h))) (ctxEq h) e

theorem forkEq (a : eval ρ x = formulaCode C) (b : eval ρ y = formulaCode D)
    (g : eval ρ z = ctxCode Γ) (i : eval ρ l = program (addr u (C.neg :: Γ)))
    (j : eval ρ r = program (addr v (D.neg :: Γ))) :
    eval ρ (fork x y z l r) = program (addr (.split C D u v) Γ) :=
  cellEq 2 (labelEq 4 (pairEq (quotedValue a) (quotedValue b))) g i j

theorem combineConjEq (h : eval ρ x = state d k (.conj A B) Γ)
    (i : eval ρ l = program (addr u ((side (!d) k A).neg :: opened d k A B Γ)))
    (j : eval ρ r = program (addr v ((side (!d) k B).neg :: opened d k A B Γ))) :
    eval ρ (combineConj x l r) = program (addr (.unpack (side d k A) (side d k B)
      (.split (side (!d) k A) (side (!d) k B) u v)) Γ) :=
  unpackEq (posEq h (lhsEq h)) (posEq h (rhsEq h)) (ctxEq h)
    (forkEq (oppEq h (lhsEq h)) (oppEq h (rhsEq h)) (expandedEq h) i j)

structure Ends where
  atomic : Term 3
  descend : Term 1
  binder : Term 3

def Ends.parts (p : Ends) : Parts where
  negativeChild := nextNeg (.var 0)
  leftChild := nextConj (.var 0) (lhs (.var 0))
  rightChild := nextConj (.var 0) (rhs (.var 0))
  binderChild := p.descend
  atomic := p.atomic
  negative := combineNeg (.var 0) (.var 1)
  conjunction := combineConj (.var 0) (.var 1) (.var 2)
  binder := p.binder

theorem small (j a : Nat) : a < node j a := Nat.lt_succ_of_le (right_le_pair j a)

theorem Ends.negRule (p : Ends) : NegRule p.parts.rules := by
  intro d k A Γ u e
  refine Traversal.Rules.unary (a := program (addr u (side (!d) k A :: Γ)))
    (p.parts.degree1 (A := A) d k Γ) (small 1 A.code) ?_ ?_
  · rw [p.parts.left1]
    change Traversal.Rules.Complete _ _ (eval _ (nextNeg (.var 0))) _
    rw [nextNegEq (sEq (state d k (.neg A) Γ))]
    exact e
  · rw [p.parts.merge1]
    exact combineNegEq (tEq _ _ _) (aEq _ _ _)

theorem Ends.conjRule (p : Ends) : ConjRule p.parts.rules := by
  intro d k A B Γ u v i j
  have h := sEq (state d k (.conj A B) Γ)
  have bound := small 2 (Coding.pair A.code B.code)
  refine Traversal.Rules.binary
    (a := program (addr u ((side (!d) k A).neg :: opened d k A B Γ)))
    (b := program (addr v ((side (!d) k B).neg :: opened d k A B Γ)))
    (p.parts.degree2 (A := A) (B := B) d k Γ)
    (Nat.lt_of_le_of_lt (left_le_pair _ _) bound)
    (Nat.lt_of_le_of_lt (right_le_pair _ _) bound) ?_ ?_ ?_
  · rw [p.parts.left2]
    simp only [parts,nextConjEq h (lhsEq h)]
    exact i
  · rw [show call p.parts.rules.right (state d k (.conj A B) Γ) = _ from nextConjEq h (rhsEq h)]
    exact j
  · rw [p.parts.merge2]
    exact combineConjEq (tEq _ _ _) (aEq _ _ _) (bEq _ _ _)

end TimeTravelZF.Arithmetic.Certificate.Descend