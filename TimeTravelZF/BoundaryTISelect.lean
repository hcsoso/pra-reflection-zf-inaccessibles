import TimeTravelZF.BoundaryTIOccurrence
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
open Answers
variable {T : Signed.Formula} {i : Nat}

/-- A single natural number picks the positive body to supply. All
parameters along the path are read from the incoming evidence. -/
def selected (T : Signed.Formula) (xs : List (Term n)) (x : Term n) :
    Nat → Signed.Formula → Formula (n+1)
  | _, .atom _ => .falsum
  | i, .neg _ => .conj (.eq (.var 0) (.numeral (i+2)))
      (oracle T (rise (.numeral (i+2))) (rise (pack xs)))
  | i, .conj A B => .imp (selected T xs (lhs x) (i+2) A).neg
      (selected T xs (rhs x) (i+2+(table A).length) B)
  | i, .ex A => selected T (lhs x :: xs) (rhs x) (i+2) A

def onLeft {V W : Formula (n+1)} (h : Proof Δ (.ex V)) :
    Proof Δ (.ex (.imp V.neg W)) := by
  refine .exElim h (.exIntro (.var 0) ?_)
  rw [Formula.open_fresh]
  exact .impIntro (.absurd (.impElim (.logical (.premise .zero))
    (.logical (.premise (.succ .zero)))))

def chooseSide {V W : Formula (n+1)} {L R : Formula n}
    (l : Proof Δ (.imp L (.ex V))) (r : Proof Δ (.imp R (.ex W))) :
    Proof Δ (.imp (.imp L.neg R) (.ex (.imp V.neg W))) := by
  refine .impIntro (casesOf (P := L) (Q := R) (.logical (.premise .zero)) ?_ ?_)
  · exact onLeft (.impElim (PRA.under _ (PRA.under _ l)) (.logical (.premise .zero)))
  · exact liftRight (.impElim (PRA.under _ (PRA.under _ r)) (.logical (.premise .zero)))

def selectPath {xs : List (Term n)} {i : Nat} (A : Signed.Formula) (pos : Position T i A)
    (scope : A.arity ≤ xs.length) (x : Term n) :
    Proof Δ (.imp (frontier xs x A) (.ex (selected T xs x i A))) := by
  match A with
  | .atom _ => exact .impIntro (.absurd (.logical (.premise .zero)))
  | .neg B =>
    refine .impIntro (.exIntro (.numeral (i+2)) ?_)
    rw [selected,Formula.instantiate,Formula.subst,Formula.subst,Stored.substOracle,
      dropRise,dropRise,Deduction.Permanent.Merge.Reserve.History.numberSubst]
    exact .conjIntro (.refl _) (publish pos.neg scope (.logical (.premise .zero)))
  | .conj B C =>
    simp only [Signed.Formula.arity,Nat.max_le] at scope
    exact chooseSide (selectPath B pos.left scope.1 (lhs x))
      (selectPath C pos.right scope.2 (rhs x))
  | .ex B =>
    exact selectPath B pos.ex (xs := lhs x :: xs) (by
      simp only [Signed.Formula.arity,List.length_cons] at *; omega) (rhs x)
termination_by structural A

def selectCall (t : Checked Δ N p s log u f x c w σ A)
    (h : Matches Δ w σ xs A.arity) (scope : A.arity ≤ xs.length)
    (no : Proof Δ (NumberTerms.formula xs A).neg) :
    Proof Δ (.ex (selected A xs x 0 A)) :=
  .impElim (selectPath A (Position.root A) scope x) (locate t h no)

end TimeTravelZF.Inaccessible.Induction.NumericBridge
