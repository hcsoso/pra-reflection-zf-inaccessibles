import TimeTravelZF.BinderIndex

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Rename

abbrev Slots (n : Nat) := Nat → Term n

def extend (v : Slots n) : Slots n := ZF.push .zero (fun i => .unary .succ (v i))
def twoSlots (x y : Term n) : Slots n := ZF.push x (ZF.push y Term.numeral)

def shapeTerm (offset : Nat) (v : Slots n) : ZF.Formula → Term n
  | .eq i j => joinCode 0 (v i) (v j)
  | .mem i j => joinCode 1 (v i) (v j)
  | .neg a => tagTerm (2+offset) (shapeTerm offset v a)
  | .conj a b => joinCode (3+offset) (shapeTerm offset v a) (shapeTerm offset v b)
  | .ex a => tagTerm (4+offset) (shapeTerm offset (extend v) a)

def Matches (Δ : List (Formula n)) (s : Program 2) (r k : Term n) (m : Nat) (u v : Slots n) :=
  ∀ i, i < m → Proof Δ (.eq (act s k r (u i)) (v i))

def Matches.more {s : Program 2} {r k : Term n} {m : Nat} {u v : Slots n}
    (h : Matches Δ s r k m u v)
    (e : Proof Δ (.eq (depth k (.unary .pred r)) (.unary .succ (depth k r)))) :
    Matches Δ s (.unary .pred r) k (m+1) (extend u) (extend v) := by
  intro i lt
  have changeDepth := mapThree (underBinders s) (Proof.refl (extend u i)) e
    (.refl (.unary .rightCode k))
  refine changeDepth.eqTrans ?_
  match i with
  | 0 => exact boundZero s _ _
  | j+1 => exact (underSucc s (u j) _ _).eqTrans (mapOne .succ (h j (Nat.lt_of_succ_lt_succ lt)))

def startAction (s : Program 2) (a b x : Term n) :
    Proof Δ (.eq (act s (key a b) a x) (.binary s x b)) :=
  (mapThree (underBinders s) (.refl x)
    ((mapTwo .sub (pairFields.left a b) (.refl a)).eqTrans (diffSelf a))
    (pairFields.right a b)).eqTrans (underZero _ _ _)

def pairMatches (a x y : Term n) :
    Matches Δ Source.substitutePair a (key a (key x y)) 2 Term.numeral (twoSlots x y) := by
  intro i lt
  match i with
  | 0 => exact (startAction _ _ _ .zero).eqTrans (slotLeft x y)
  | 1 => exact (startAction _ _ _ .one).eqTrans (slotRight x y)
  | i+2 => exact False.elim (by omega)

def pairAction (s : Program 2) (r k x y : Term n) :
    Matches Δ s r k 2 (twoSlots x y) (twoSlots (act s k r x) (act s k r y)) := by
  intro i lt
  match i with
  | 0 | 1 => exact .refl _
  | i+2 => exact False.elim (by omega)

theorem extendNumerals : extend (Term.numeral : Slots n) = Term.numeral := by
  funext i
  cases i <;> rfl

def fixedSyntax (xs : Fin 1 → Term n) : (a : ZF.Formula) →
    Proof Δ (.eq (.app (fixedZF 1 a) xs) (shapeTerm 0 Term.numeral a))
  | .eq i j => fixedEq 0 (binaryComp .pairCode _ _ xs (numeralEquation xs i) (numeralEquation xs j))
  | .mem i j => fixedEq 1 (binaryComp .pairCode _ _ xs (numeralEquation xs i) (numeralEquation xs j))
  | .neg a => fixedEq 2 (fixedSyntax xs a)
  | .conj a b => fixedEq 3 (binaryComp .pairCode _ _ xs (fixedSyntax xs a) (fixedSyntax xs b))
  | .ex a => by
    rw [shapeTerm,extendNumerals]
    exact fixedEq 4 (fixedSyntax xs a)

end TreeScan.Rename
end TimeTravelZF.Aux.Replay.Numeric.Internal
