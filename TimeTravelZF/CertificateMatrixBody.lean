import TimeTravelZF.CertificateInnerScript

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MatrixCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)
abbrev P := Program 2
open DenialCode (tagged taggedEq paired pairedEq tagCode pairCodeOf tagEq joinEq)
open Script.Counter (matrixCode block bindRev omegaCode)

def step :=
  let fields := paired (Target.numerals.apply₁ Target.l) (Target.numerals.apply₁ Target.r)
  let pair := paired (fetch Target.l W) (fetch Target.r W)
  choose 0 (tagged 0 fields) (choose 1 (tagged 1 fields)
    (choose 2 (tagged 2 (fetch Target.raw W))
      (choose 3 (tagged 3 pair) (tagged 4 (fetch Target.raw W)))))
def shape := scan step
def S (x : Nat) := atKey step x 0

theorem nodeEq (j x : Nat) :
    S (node j x) =
      if j = 0 then tagCode 0 (pairCodeOf (Target.N (unpair x).1) (Target.N (unpair x).2))
      else if j = 1 then tagCode 1 (pairCodeOf (Target.N (unpair x).1) (Target.N (unpair x).2))
      else if j = 2 then tagCode 2 (S x)
      else if j = 3 then tagCode 3 (pairCodeOf (S (unpair x).1) (S (unpair x).2))
      else tagCode 4 (S x) := by
  obtain ⟨a,b,rfl⟩ : ∃ a b, x = Coding.pair a b := ⟨_,_,(pair_unpair _).symm⟩
  unfold S
  rw [evalScan]
  change (choose 0 _ (choose 1 _ (choose 2 _ (choose 3 _ _)))).eval
    (Indexed.env step _ _) = _
  simp only [choice,taggedEq,pairedEq,app₁,Target.leftAt,Target.rightAt,previous,
    previousL,previousR,unpair_pair,Target.N]

theorem slots (n : Nat) :
    Rename.extend (Term.numeral (n := n)) = Term.numeral := by
  funext i
  cases i <;> rfl

theorem shapeEq (n : Nat) (B : ZF.Formula) :
    S B.code = term (Rename.shapeTerm (n := n) 0 Term.numeral B) := by
  induction B with
  | eq i j =>
    rw [ZF.Formula.code,nodeEq,unpair_pair,Target.numeralEq i n,Target.numeralEq j n]
    exact joinEq 0 _ _
  | mem i j =>
    rw [ZF.Formula.code,nodeEq,unpair_pair,Target.numeralEq i n,Target.numeralEq j n]
    exact joinEq 1 _ _
  | neg b ih => rw [ZF.Formula.code,nodeEq,ih]; exact tagEq 2 _
  | conj a b l r => rw [ZF.Formula.code,nodeEq,unpair_pair,l,r]; exact joinEq 3 _ _
  | ex b ih => rw [ZF.Formula.code,nodeEq,ih,Rename.shapeTerm,slots]; exact tagEq 4 _

def body := shape.apply₂ (ArithmeticTranslation.bodyAt valuePair) (.zero 2)
theorem bodyEq (m n : Nat) (A : Signed.Formula) :
    body.eval (two m A.code) = term (matrixCode (n := n) m A) := by
  rw [body,app₂,ArithmeticTranslation.eval_bodyAt _ eval_valuePair,Symbol.zeroEval]
  exact shapeEq n _

def bodyTerm : Term 2 := .binary body (.var 0) (.var 1)
theorem bodyEval (m : Nat) (A : Signed.Formula) :
    Pattern.eval (two m A.code) bodyTerm =
      term (Transfer.Tuple.body A (Reflection.variables m)) := by
  rw [bodyTerm,Layout.generic,bodyEq m (m+1),Transfer.Tuple.body,Reflection.variables,List.length_ofFn]

end TimeTravelZF.Arithmetic.Certificate.MatrixCode