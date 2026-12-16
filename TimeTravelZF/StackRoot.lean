import TimeTravelZF.FrameScope

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script.Scan
open ZF.ScriptStack

def cert (g w : Program 2) (test : Program 3) :=
  sourcePair w g (check (guarded test))

/-- The empty case is automatic. A local translation sees only the
expanded child stacks and must return a certified parent above the tail. -/
structure Local (g w : Program 2) (test : Program 3) where
  step : ∀ {m : Nat} {Γ : List (Formula m)} (f t a b : Term m),
    Proof Γ (nonzeroTerm (.binary rules f t)) →
    Proof Γ (.eq (.ternary (check (guarded test)) (.binary rules f t) a b) .one) →
    Proof Γ (checked (guarded test) (.binary .nodeCode f t) (.binary g f a) (.binary w f b))

variable {g w : Program 2} {test : Program 3}

def localRules (r : Local g w test) : (cert g w test).Rules :=
  (cert g w test).nodeRules ⟨emptyCheck _, r.step⟩

def topEq (g : Program 2) (p : Term n) :
    Proof Δ (.eq (.unary (compiler g) p) (hd (outputStack g p))) := by
  let xs : Fin 1 → Term n := Fin.cases p Fin.elim0
  exact unaryComp .leftCode _ xs (unaryComp .pred _ xs
    (unaryComp (assembleP g) frameTrace xs (.refl _)))

def rootRow (r : Local g w test) (p : Term n) (ok : Proof Δ (.eq (.unary refuteZF p) .one)) :
    Proof Δ (.eq (.ternary test (frame p .zero .zero)
      (.unary (compiler g) p) (.unary (compiler w) p)) .one) := by
  have allRows := sourceAssembly g w _ (localRules r) p ok
  have row := Proof.conjRight (Proof.conjRight (singleton (guarded test)
    (x := frame p .zero .zero) allRows))
  exact (mapThree test (.refl _) (topEq g p) (topEq w p)).eqTrans (guardElim test (nilScope _) row)

def formulaRow (r : Local g w test) (p a : Term n)
    (ok : Proof Δ (.eq (.binary checkZF p a) .one))
    (ctx : Proof Δ (inScope .zero (denied a))) :
    let s := firstState p (denied a)
    Proof Δ (.eq (.ternary test (frame p .zero (denied a))
      (hd (Certification.assembled g rules p s)) (hd (Certification.assembled w rules p s))) .one) := by
  have allRows := proofAssembly g w _ (localRules r) p a ok
  have row := Proof.conjRight (Proof.conjRight (singleton (guarded test)
    (x := frame p .zero (denied a)) allRows))
  exact guardElim test ctx row

end Script.Scan

end TimeTravelZF.Aux.Replay.Numeric.Internal
