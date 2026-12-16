import TimeTravelZF.BookTruth

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Eval
open Source.Quote Library.Encode
variable {w a b c d : Term n}
open Travel Travel.Inputs
variable {f t s i h : Term n}

def holds (w f : Term n) :=
  Formula.imp (.eq (hd f) (.numeral 6)) (.eq (.binary numberAt w (lhs f)) (.binary numberAt w (rhs f)))

def schema : Formula 2 := holds (.var 1) (.var 0)
theorem free : QuantifierFree schema := .imp (.eq _ _) (.eq _ _)
def test := (Test.code schema).apply₂ (leftCode.apply₁ (.proj 0 : Program 2)) (.proj 1)
def sound (w g : Term n) := aligned test w g g g

def rowCode (w f x t : Term n) :
    Proof Δ (.eq (.binary test (Travel.pair f (Travel.pair x t)) w)
      (.binary (Test.code schema) f w)) := by
  let key := Travel.pair f (Travel.pair x t)
  let ys : Fin 2 → Term n := Fin.cases key (Fin.cases w Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) ys) key) := .equation (.proj 0 ys)
  exact binaryComp (Test.code schema) _ (.proj 1) ys
    ((unaryComp .leftCode _ ys e).eqTrans (pairFields.left _ _)) (.equation (.proj 1 ys))

theorem inst (w f : Term n) :
    schema.subst (Fin.cases f (Fin.cases w Fin.elim0)) = holds w f := by
  simp only [schema,holds,hd,lhs,rhs,tl,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.numeral,Term.subst_zero,Term.subst,Fin.cases_zero]
  rfl

def give (x t : Term n) (ok : Proof Δ (holds w f)) : Proof Δ (row test w f x t) := by
  rw [← inst] at ok
  exact (rowCode _ _ _ _).eqTrans ((Test.correct (Fin.cases f (Fin.cases w Fin.elim0)) free).give ok)
def take (ok : Proof Δ (row test w f x t)) : Proof Δ (holds w f) := by
  rw [← inst]
  exact (Test.correct (Fin.cases f (Fin.cases w Fin.elim0)) free).take
    ((rowCode _ _ _ _).symmEq.eqTrans ok)

def empty (w : Term n) : Proof Δ (sound w .zero) := Inputs.initial _ _
def addEntry (old : Proof Δ (sound w g)) (ok : Proof Δ (holds w f)) :
    Proof Δ (sound w (push f g)) := Inputs.extend old (give _ _ ok)
def atMember (old : Proof Δ (sound w g)) (hit : Proof Δ (Travel.mem g f)) :
    Proof Δ (holds w f) :=
  take (Proof.conjRight (Proof.conjRight (Inputs.select old hit)))

def restrict (old : Proof Δ (sound w g)) (inc : Proof Δ (Travel.sub h g)) :
    Proof Δ (sound w h) :=
  Inputs.build (.refl _) (.refl _) (.impIntro (give _ _
    (atMember (PRA.under _ old) (included (PRA.under _ inc) (available assumeEq)))))

def denied (old : Proof Δ (sound w g)) (f : Term n) : Proof Δ (sound w (deniedCtx f g)) :=
  addEntry old (.impIntro (.absurd (.impElim (Anchor.distinct 8 6 (by decide))
    ((headEq _ _).symmEq.eqTrans assumeEq))))
end Eval
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
