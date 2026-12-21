import TimeTravelZF.CertificateSessionCutExclude

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.UnaryRead
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan TreeScan.Travel
open TreeScan.Travel.Inputs.Archive
variable {n : Nat} {Δ : List (Formula n)} {x g y z f c : Term n} {slot : Slot 2}
set_option maxHeartbeats 2000000




open TreeScan.Separate

/-- The leaf test reads the node and the current context. The two recursive
answers can be changed independently, including across different scanners. -/
def leafLaw (j : Nat) (keys : List (Program 1)) (σ : Fin 6 → Term n) :=
  let test := Leaf.rule j keys
  Formula.imp (readAt test (σ 0) (σ 1) (σ 2) (σ 3))
    (readAt test (σ 0) (σ 1) (σ 4) (σ 5))

def leafProof (j : Nat) (keys : List (Program 1)) (σ : Fin 6 → Term n) :
    Proof [] (leafLaw j keys σ) := by
  let A := readAt (Leaf.rule j keys) (σ 0) (σ 1) (σ 2) (σ 3)
  have h : Proof [A] A := .logical (.premise .zero)
  have args := (Leaf.test j keys (σ 0) (σ 2) (σ 3) (.refl _) (.conjLeft h)).elim (.conjRight h)
  exact .impIntro (.conjIntro (.conjLeft h)
    ((Leaf.test j keys (σ 0) (σ 4) (σ 5) (.refl _) (.conjLeft h)).intro args))

theorem leafSub (j : Nat) (keys : List (Program 1)) (σ : Fin 6 → Term n) :
    (leafLaw j keys Term.var).subst σ = leafLaw j keys σ := by
  simp only [leafLaw,readAt,Formula.subst,TreeScan.ctx,TreeScan.fields,hd,
    Term.subst_ternary,Term.subst_unary,Term.subst_one,Term.subst]
  all_goals rfl

def changeLeaf {q : Program 3} (j : Nat) (keys : List (Program 1)) (r : Program 3)
    (bound : Slot.formulaPeak (leafLaw j keys Term.var) < slot.arity)
    (h : Procedure slot Δ (enabled (Leaf.rule j keys) q x g)) :
    Procedure slot Δ (enabled (Leaf.rule j keys) r x g) := by
  let left := fun p => Term.unary (TreeScan.scan p) (TreeScan.lhs x)
  let right := fun p => Term.unary (TreeScan.scan p) (TreeScan.rhs x)
  let σ : Fin 6 → Term n := Fin.cases x (Fin.cases g (Fin.cases (left q)
    (input (right q) (left r) (right r))))
  have e : Procedure slot Δ (leafLaw j keys σ) := by
    rw [← leafSub]
    exact .fixed σ (leafProof _ _ _) bound
  exact e.impElim h

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.UnaryRead