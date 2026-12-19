import TimeTravelZF.BoundaryTIResponse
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

open Witness Answers

def packet (T : Signed.Formula) (g : Term n) (xs : List (Term n)) (i : Nat) (A : Signed.Formula) :=
  let ys := xs.map rise
  let z := Term.var (n := n+1) 0
  Formula.ex (.conj (issued ys i A z)
    (Stored.valid (Stored.fact T) (batch ys (snd z) i (rise g) A)))

def supply {T : Signed.Formula} {i : Nat}
    (pos : Position T i A) (scope : A.arity ≤ xs.length)
    (old : Proof Δ (Stored.valid (Stored.fact T) g))
    (yes : Proof Δ (NumberTerms.formula xs A)) :
    Proof Δ (packet T g xs i A) := by
  let G := Stored.valid (Stored.fact T) g
  let E := issued (xs.map rise) i A (.var 0)
  have use : Proof Δ (.imp G (packet T g xs i A)) := by
    refine .impIntro (.exElim (PRA.under G (issue i (produce xs A yes))) (.exIntro (.var 0) ?_))
    rw [Formula.open_fresh]
    have ok : Proof (E :: (G :: Δ).map Formula.weaken) G.weaken := .logical (.premise (.succ .zero))
    unfold G at ok
    rw [Stored.wkValid] at ok
    have h : Proof (E :: (G :: Δ).map Formula.weaken) E := .logical (.premise .zero)
    exact .conjIntro h (register A pos (by simpa using scope) (.conjRight h) ok)
  exact .impElim use old

def alternative {L R C D : Formula n} (l : Proof Δ (.imp L C)) (r : Proof Δ (.imp R D)) :
    Proof Δ (.imp (.imp L.neg R) (.imp C.neg D)) := by
  refine .impIntro (.impIntro (.impElim (PRA.under _ (PRA.under _ r)) ?_))
  exact .impElim (.logical (.premise (.succ .zero))) (.impIntro
    (.impElim (.logical (.premise (.succ .zero)))
      (.impElim (PRA.under _ (PRA.under _ (PRA.under _ l))) (.logical (.premise .zero)))))

def offer (T : Signed.Formula) (N p s log g : Term n) :
    (u f x c w : Term n) → (Nat → Num) → List (Term n) → Nat → Signed.Formula → Formula n
  | _, _, _, _, _, _, _, _, .atom _ => .falsum
  | u, f, x, c, w, σ, xs, i, .neg B =>
    .conj (.conj (callback N p s log u f x c)
      (.conj (compatible (quoted σ B) (tl f)) (agreement w u (quoted σ B) (tl f))))
      (packet T g xs (i+2) B)
  | u, f, x, c, w, σ, xs, i, .conj B C =>
    .imp (offer T N p s log g u (lhs f) (lhs x) (lhs c) w σ xs (i+2) B).neg
      (offer T N p s log g u (rhs f) (rhs x) (rhs c) w σ xs (i+2+(table B).length) C)
  | u, f, x, c, w, σ, xs, i, .ex B =>
    offer T N p s log g (Env.extended true u (lhs x)) (tl f) (rhs x) (lhs c)
      (Env.extended true w (lhs x)) (Aux.under σ) (lhs x :: xs) (i+2) B

end TimeTravelZF.Inaccessible.Induction.NumericBridge
