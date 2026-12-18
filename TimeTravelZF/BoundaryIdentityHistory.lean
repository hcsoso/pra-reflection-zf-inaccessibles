import TimeTravelZF.BoundaryIdentityCopy
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Identity
open Travel.Agreement.ProofTree.Depth
variable {T U V M O W X Y Z I : Term n}

namespace Picture
def schema (k : Nat) : Formula 4 := link k (.var 0) (.var 1) (.var 2) (.var 3)
theorem free (k : Nat) : QuantifierFree (schema k) :=
  .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
def values (u b i y : Term n) : Fin 4 → Term n :=
  Fin.cases u (Fin.cases b (Fin.cases i (Fin.cases y Fin.elim0)))
theorem inst (k : Nat) (u b i y : Term n) :
    (schema k).subst (values u b i y) = link k u b i y := by
  simp only [schema,link,inBoard,width,Internal.lower,agree,Ledger.related,Ledger.flagAt,
    Ledger.timeAt,Ledger.point,Travel.stamp,Travel.dots,Env.get,view,colors,mapped,indices,
    pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  all_goals rfl

def inputs : Arguments 2 4 :=
  let t := Program.proj (n := 2) 1
  let r := rightCode.apply₁ t
  .cons (leftCode.apply₁ t) (.cons (leftCode.apply₁ r) (.cons (.proj 0)
    (.cons (getDefault.apply₂ (rightCode.apply₁ r) (.proj 0)) .nil)))
def test (k : Nat) : Program 2 := .comp (Inputs.Test.code (schema k)) inputs
def data (u b h : Term n) := pair u (pair b h)
def valid (k : Nat) (u b h : Term n) := Inputs.passes (test k) (size h) (data u b h)

def equation (k : Nat) (u b h i : Term n) :
    Proof Δ (.eq (.binary (test k) i (data u b h))
      (.app (Inputs.Test.code (schema k)) (values u b i (Env.get h i)))) := by
  let ys := args i (data u b h)
  have packed : Proof Δ (.eq (.app (.proj 1) ys) (pair u (pair b h))) := .equation (.proj 1 ys)
  have rest := Target.right packed
  have idx : Proof Δ (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  refine Proof.replaceArgs (f := Inputs.Test.code (schema k)) (xs := argumentTerms ys inputs)
    (ys := values u b i (Env.get h i)) (.equation (.comp _ inputs ys)) ?_
  exact Inputs.Annotation.consEq (Target.left packed) (Inputs.Annotation.consEq (Target.left rest)
    (Inputs.Annotation.consEq idx (Inputs.Annotation.consEq
      (binaryComp getDefault _ _ ys (Target.right rest) idx) (fun j => Fin.elim0 j))))

def read (ok : Proof Δ (valid k u b h)) (lt : Proof Δ (Inputs.inRange h i)) :
    Proof Δ (link k u b i (Env.get h i)) := by
  rw [← inst]
  exact (Inputs.Test.correct _ (free k)).take ((equation _ _ _ _ _).symmEq.eqTrans
    (Inputs.read ok lt))

def give (ok : Proof Δ (link k u b i (Env.get h i))) :
    Proof Δ (Inputs.ok (test k) i (data u b h)) := by
  rw [← inst] at ok
  exact (equation _ _ _ _ _).eqTrans ((Inputs.Test.correct _ (free k)).give ok)

def build (step : ∀ {P : Formula n} {i : Term n}, Proof (P :: Δ) (Inputs.inRange h i) →
    Proof (P :: Δ) (link k u b i (Env.get h i))) : Proof Δ (valid k u b h) :=
  Inputs.certify (.impIntro (give (step assumeEq)))

def recordAt (k : Nat) (p b a : Term n) :=
  let page := Env.get p (Return.tick a)
  Formula.conj (Inputs.inRange p (Return.tick a)) (valid k page b (Return.history a))

def movePage (e : Proof Δ (.eq u v)) (ok : Proof Δ (valid k u b h)) :
    Proof Δ (valid k v b h) :=
  (mapTwo (Inputs.check (test k)) (.refl _) (mapTwo .pairCode e.symmEq (.refl _))).eqTrans ok

def common (left : Proof Δ (valid k t u v)) (right : Proof Δ (valid k t b a))
    (lx : Proof Δ (Inputs.inRange v i)) (rx : Proof Δ (Inputs.inRange a i)) :
    Proof Δ (link k u b (Env.get v i) (Env.get a i)) := by
  have l := Proof.conjRight (read left lx)
  have r := Proof.conjRight (read right rx)
  exact .conjIntro (.conjLeft l) (.conjIntro (.conjLeft r)
    (Ledger.transitive (Ledger.reverse (.conjRight l)) (.conjRight r)))

end Picture
end Identity
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
