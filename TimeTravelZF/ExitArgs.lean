import TimeTravelZF.ExitFields

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Exit
open Script.Scan Anchor Lowering
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg : Term n}

def premise (l : Term n) := tl (hd (snd (snd (hd l))))
def premP := bodyP (tagP (rightCode.apply₁ (rightCode.apply₁ (tagP childP))))

variable {op : Nat}

def Fields.prem (f : Fields Δ c op d g l w xs) :
    Proof Δ (.eq (.app (query premP) (env c)) (get g xs (premise l))) := by
  have child : Proof Δ (.eq (.app childP (env c)) l) := f.child
  exact f.read (moreEq (firstEq (unaryComp .rightCode _ (env c)
    (unaryComp .rightCode _ (env c) (firstEq child)))))

def clash (f : Fields Δ c 0 a g l w xs) :
    Proof Δ (.eq (.unary terminalArgs c) (pair (get g xs (neg a)) (get g xs a))) :=
  takeLt 0 _ (p := opcode) (xs := env c) f.tag
    (binaryComp .pairCode _ _ (env c) (f.deny (q := operand) f.data) (f.read (q := operand) f.data))

def leftArg (f : Fields Δ c op (pair a b) g l w xs) :
    Proof Δ (.eq (.app (leftCode.apply₁ operand) (env c)) a) :=
  (unaryComp .leftCode operand (env c) f.data).eqTrans (pairFields.left _ _)

def rightArg (f : Fields Δ c op (pair a b) g l w xs) :
    Proof Δ (.eq (.app (rightCode.apply₁ operand) (env c)) b) :=
  (unaryComp .rightCode operand (env c) f.data).eqTrans (pairFields.right _ _)

def splitArgs (f : Fields Δ c 4 (pair a b) g l w xs) :
    Proof Δ (.eq (.unary terminalArgs c)
      (pair (get g xs (neg (push (.numeral 9) (pair a b))))
        (push (.numeral 2) (pair (get g xs a) (get g xs b))))) := by
  have e : Proof Δ (.eq (.app opcode (env c)) (.numeral 4)) := f.tag
  exact skipLt 1 3 _ e (takeLt 4 _ e (binaryComp .pairCode _ _ (env c)
    (f.deny (tagged 9 (q := operand) (c := c) f.data))
    (tagged 2 (c := c) (binaryComp .pairCode _ _ (env c) (f.read (leftArg f)) (f.read (rightArg f))))))

def objectArgs (f : Fields Δ c 7 (pair a b) g l w xs) :
    Proof Δ (.eq (.unary terminalArgs c)
      (pair (get g xs (neg (push (.numeral 10) a)))
        (push (.numeral 3) (pair (.binary objectAt w b) (get g xs (premise l)))))) := by
  have e : Proof Δ (.eq (.app opcode (env c)) (.numeral 7)) := f.tag
  have obj := binaryComp objectAt frameP _ (env c) f.frameEq (rightArg f)
  exact skipLt 1 6 _ e (skipLt 5 2 _ e (takeLt 7 _ e (binaryComp .pairCode _ _ (env c)
    (f.deny (tagged 10 (leftArg f)))
    (tagged 3 (c := c) (binaryComp .pairCode _ _ (env c) obj f.prem)))))

def numberArgs (f : Fields Δ c 9 (pair a b) g l w xs) :
    Proof Δ (.eq (.unary terminalArgs c)
      (pair (get g xs (neg (push (.numeral 11) a)))
        (push (.numeral 4) (pair (.binary numberAt w b) (get g xs (premise l)))))) := by
  have e : Proof Δ (.eq (.app opcode (env c)) (.numeral 9)) := f.tag
  have num := binaryComp numberAt frameP _ (env c) f.frameEq (rightArg f)
  exact skipLt 1 8 _ e (skipLt 5 4 _ e (skipLt 8 1 _ e (binaryComp .pairCode _ _ (env c)
    (f.deny (tagged 11 (leftArg f)))
    (tagged 4 (c := c) (binaryComp .pairCode _ _ (env c) num f.prem)))))

end TreeScan.Travel.Exit

end TimeTravelZF.Aux.Replay.Numeric.Internal
