import TimeTravelZF.BoundaryTIProject
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.NumericBridge
open Arithmetic Arithmetic.Program PRLogic PRA Aux
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library Library.Encode Source.Quote
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}
  {xs : List (Term n)} {σ : Nat → Num} {d : Nat} {D : Signed.Atom}
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan Lowering
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
variable {N p s log f g c u a b : Term n} {A B : Signed.Formula}
open Inputs.Archive Inputs.Archive.Links

/-- Search only through the positive part of the certificate. At a
negative occurrence the receiver needs a true instance of its body.
The numerical witness comes from the actual evidence, not the oracle. -/
def frontier (xs : List (Term n)) (x : Term n) : Signed.Formula → Formula n
  | .atom _ => .falsum
  | .neg A => NumberTerms.formula xs A
  | .conj A B => .imp (frontier xs (lhs x) A).neg (frontier xs (rhs x) B)
  | .ex A => frontier (lhs x :: xs) (rhs x) A

def combine {L R C D : Formula n}
    (l : Proof Δ (.imp L.neg C)) (r : Proof Δ (.imp R.neg D)) :
    Proof Δ (.imp (Formula.imp L.neg R).neg (.conj C D)) := by
  let E := (Formula.imp L.neg R).neg
  have no : Proof (E :: Δ) E := .logical (.premise .zero)
  have left : Proof (E :: Δ) L.neg :=
    .impIntro (.impElim (PRA.under _ no) (.impIntro (.absurd (.impElim
      (.logical (.premise .zero)) (.logical (.premise (.succ .zero)))))))
  have right : Proof (E :: Δ) R.neg :=
    .impIntro (.impElim (PRA.under _ no) (.impIntro (.logical (.premise (.succ .zero)))))
  exact .impIntro (.conjIntro (.impElim (PRA.under _ l) left) (.impElim (PRA.under _ r) right))

def recover {u f x c w : Term n} {σ : Nat → Num} {xs : List (Term n)} (A : Signed.Formula) (t : Checked Δ N p s log u f x c w σ A)
    (h : Matches Δ w σ xs A.arity) :
    Proof Δ (.imp (frontier xs x A).neg (NumberTerms.formula xs A)) := by
  match A with
  | .atom D => exact .impIntro (PRA.under _ (t.toLinked.atom h))
  | .neg _ => exact .impIntro (.logical (.premise .zero))
  | .conj A B =>
    have kids := t.both
    exact combine (recover A kids.1 (h.restrict (Nat.le_max_left _ _)))
      (recover B kids.2 (h.restrict (Nat.le_max_right _ _)))
  | .ex A =>
    have le : A.arity ≤ (Signed.Formula.ex A).arity + 1 := by
      simp only [Signed.Formula.arity]; omega
    have body := recover A t.child ((h.extend (lhs x)).restrict le)
    refine .impIntro (.exIntro (lhs x) ?_)
    rw [Answers.openChild]
    exact .impElim (PRA.under _ body) (.logical (.premise .zero))
termination_by structural A

def locate (t : Checked Δ N p s log u f x c w σ A)
    (h : Matches Δ w σ xs A.arity) (no : Proof Δ (NumberTerms.formula xs A).neg) :
    Proof Δ (frontier xs x A) :=
  .impElim (.peirce (B := .falsum)) (.impIntro (.absurd (.impElim (PRA.under _ no)
    (.impElim (PRA.under _ (recover A t h)) (.logical (.premise .zero))))))

end TimeTravelZF.Inaccessible.Induction.NumericBridge
