import TimeTravelZF.TransferTerms

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Fusion
open Script.Scan ZF.Bisimulation Rename
open Commute (remS remT envS envT delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)

/-- The second action may already be under a fixed number of binders. -/
structure Scheme where
  first : Program 2
  second : Program 2
  direct : Program 2
  offset : Nat
  arg : Nat
  law : ∀ {m : Nat} {Γ : List (Formula m)} (i : Term m),
    Proof Γ (.eq (.ternary (underBinders second) (.binary first i .zero)
      (.numeral offset) (.numeral arg)) (.binary direct i .zero))

def pad (p : Program 2) (h i c j : Term n) :
    Proof Δ (.eq (.ternary (underBinders p) (.binary .add h i) (.binary .add h c) j)
      (.binary .add h (.ternary (underBinders p) i c j))) := by
  refine casesOf (P := Internal.lower i c) (Q := upper i c) (Internal.compare i c) ?_ ?_
  · have le : Proof (Internal.lower i c :: Δ) (Internal.lower i c) := assumeEq
    have gap := (mapTwo .sub ((mapTwo .add (.refl h) le.symmEq).eqTrans
      (addAssoc _ _ _).symmEq) (.refl (.binary .add h c))).eqTrans (cancelFirst _ _)
    exact (freeSlot p j (Raise.addLeft h le)).eqTrans
      ((mapTwo .add (.refl _) (mapTwo p gap (.refl j))).eqTrans
        ((addAssoc _ _ _).eqTrans (mapTwo .add (.refl _) (freeSlot p j le).symmEq)))
  · have lt : Proof (upper i c :: Δ) (upper i c) := assumeEq
    have more := replaceBound (.refl _) (addSucc h i) (Raise.addLeft h (PairRange.strictBound lt))
    exact (fixedSlot p j (toUpper more)).eqTrans (mapTwo .add (.refl _) (fixedSlot p j lt).symmEq)

def slot (s : Scheme) (x h : Term n) :
    Proof Δ (.eq (.ternary (underBinders s.second)
      (.ternary (underBinders s.first) x h .zero) (.binary .add h (.numeral s.offset)) (.numeral s.arg))
      (.ternary (underBinders s.direct) x h .zero)) := by
  refine casesOf (P := Internal.lower x h) (Q := upper x h) (Internal.compare x h) ?_ ?_
  · have le : Proof (Internal.lower x h :: Δ) (Internal.lower x h) := assumeEq
    exact (mapThree (underBinders s.second) (freeSlot s.first .zero le) (.refl _) (.refl _)).eqTrans
      ((pad _ _ _ _ _).eqTrans ((mapTwo .add (.refl h) (s.law _)).eqTrans
        (freeSlot s.direct .zero le).symmEq))
  · have lt : Proof (upper x h :: Δ) (upper x h) := assumeEq
    have more := extendBound (fitOfGap (Proof.refl (.binary .add h (.numeral s.offset))))
      (PairRange.strictBound lt)
    exact (mapThree (underBinders s.second) (fixedSlot s.first .zero lt) (.refl _) (.refl _)).eqTrans
      ((fixedSlot s.second _ (toUpper more)).eqTrans (fixedSlot s.direct .zero lt).symmEq)

def inner (s : Scheme) (a r k : Term n) := Rename.entry s.first a r k
def agrees (s : Scheme) (a r k t w : Term n) :=
  Formula.eq (Rename.entry s.second (inner s a r k) t w) (Rename.entry s.direct a r k)

structure Sync (Δ : List (Formula n)) (s : Scheme) (a r k t w : Term n) where
  src : Room Δ a r k
  dst : Room Δ (inner s a r k) t w
  level : Proof Δ (.eq (depth w t) (.binary .add (depth k r) (.numeral s.offset)))
  leftData : Proof Δ (.eq (.unary .rightCode k) .zero)
  rightData : Proof Δ (.eq (.unary .rightCode w) (.numeral s.arg))

end TreeScan.Fusion

end TimeTravelZF.Aux.Replay.Numeric.Internal
