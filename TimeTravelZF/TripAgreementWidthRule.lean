import TimeTravelZF.TripAgreementWidthCourse

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

open Inputs
open ObjectWalk.DiagonalRead (accepts)
def opcode (x : Term n) := hd (instr x)
def atom (j : Nat) (x : Term n) := Formula.eq (opcode x) (.numeral j)

/-- The instance instruction uses its supplied argument immediately.
Only weakening, cut, unpack and witness enter a subtree. -/
def localCheck (x d l b r : Term n) :=
  Formula.conj (.imp (atom 1 x) (.eq l .one))
    (.conj (.imp (atom 2 x) (.conj (accepts d (argument x)) (.conj (.eq l .one) (.eq r .one))))
    (.conj (.imp (atom 3 x) (.eq l .one))
    (.conj (.imp (atom 6 x) (.eq b .one))
      (.imp (atom 7 x) (Internal.lower d (.unary .succ (snd (argument x))))))))

def schema : Formula 5 := localCheck (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

def rule := Test.code schema
def valid (x d : Term n) := Formula.eq (run rule x d) .one
def checks (x d l r : Term n) := localCheck x d (run rule l d)
  (run rule l (.unary .succ d)) (run rule r d)

theorem inst (x d l r : Term n) :
    schema.subst (args rule x d l r) = checks x d l r := by
  simp only [schema,checks,localCheck,atom,opcode,argument,instr,TreeScan.fields,hd,tl,snd,
    accepts,Internal.lower,args,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_one,Term.numeral,Term.subst_zero,Term.subst]
  rfl

def inspect (s u g l r d : Term n) :
    let x := Stock.cellTerm s u g l r
    Tests Δ (args rule x d l r) rule (checks x d l r) := by
  let x := Stock.cellTerm s u g l r
  have h := Test.correct (n := n) (args rule x d l r) free
  rw [inst] at h
  exact ⟨h.give,h.take⟩

def openCell (ok : Proof Δ (valid (Stock.cellTerm s u g a b) d)) :
    Proof Δ (checks (Stock.cellTerm s u g a b) d a b) :=
  (inspect _ _ _ _ _ _).elim ((unfoldNode rule _ _ _ _).symmEq.eqTrans ok)

def closeCell (ok : Proof Δ (checks (Stock.cellTerm s u g a b) d a b)) :
    Proof Δ (valid (Stock.cellTerm s u g a b) d) :=
  (unfoldNode rule _ _ _ _).eqTrans ((inspect _ _ _ _ _ _).intro ok)

def tag (s : Term n) (j : Nat) (a g l r : Term n) :
    Proof Δ (atom j (Stock.cellTerm s (tagTerm j a) g l r)) := by
  have header := headEq (Δ := Δ) (pair s (pair (tagTerm j a) g)) (pair l r)
  have key := (mapOne .rightCode header).eqTrans (pairFields.right _ _)
  have op := (mapOne .leftCode key).eqTrans (pairFields.left _ _)
  exact (mapOne .leftCode (mapOne .pred op)).eqTrans (headEq _ _)

def other {j k : Nat} {R : Formula n} (op : Proof Δ (atom j x)) (ne : j ≠ k) :
    Proof Δ (.imp (atom k x) R) := by
  exact .impIntro (.absurd (.impElim (Anchor.distinct j k ne)
    ((PRA.under _ op.symmEq).eqTrans assumeEq)))
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
