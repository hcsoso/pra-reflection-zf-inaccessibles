import TimeTravelZF.TripAgreementFusionInduction

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}

open Cert (sent)
open Cert.Vault.Correspondence (agreement)
open Cert.Vault.Special
open Annotation (origin)
open Denials (rank)
variable {key : Term n}

/-- The source and destination may have different object bindings.
Numerical agreement compares their formulas after closing, while
compatibility retains the shape and rank information needed at leaves. -/
def invariantAt (N p s log key t h v m y f g x c : Term n) :=
  Formula.conj (walk N p s log t h v m y f g x c)
    (.conj (Internal.lower (rank key) (rank g)) (.conj (compatible g f) (agreement y v g f)))

theorem freeInvariant (N p s log key t h v m y f g x c : Term n) :
    QuantifierFree (invariantAt N p s log key t h v m y f g x c) :=
  .conj (freeWalk _ _ _ _ _ _ _ _ _ _ _ _ _) (.conj (.eq _ _) (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _)))

def comparison (h₀ : Proof Δ (invariantAt N p s log key t h v m y f g x c)) :
    Proof Δ (.conj (compatible g f) (agreement y v g f)) := .conjRight (.conjRight h₀)

def paid (h₀ : Proof Δ (invariantAt N p s log key t h v m y f g x c)) :
    Proof Δ (Internal.lower (rank key) (rank g)) := .conjLeft (.conjRight h₀)

def arithmeticPair (e : Proof Δ (agreement y v (joinCode 9 a b) (joinCode 9 f g))) :
    Proof Δ (.conj (agreement y v a f) (agreement y v b g)) := by
  have both := Library.Partial.Walk.strip 9 ((Cert.Vault.Dynamic.conjunction true a b (Env.nums y)).symmEq.eqTrans
    (e.eqTrans (Cert.Vault.Dynamic.conjunction true f g (Env.nums v))))
  exact .conjIntro ((pairFields.left _ _).symmEq.eqTrans (Annotation.head both))
    ((pairFields.right _ _).symmEq.eqTrans (Annotation.tail both))

def arithmeticObject (i j : Term n) (e : Proof Δ (agreement y v (tagTerm 10 g) (tagTerm 10 f))) :
    Proof Δ (agreement (Env.extended false y i) (Env.extended false v j) g f) := by
  have body := Library.Partial.Walk.strip 10 ((Cert.Vault.Dynamic.object true g (Env.nums y)).symmEq.eqTrans
    (e.eqTrans (Cert.Vault.Dynamic.object true f (Env.nums v))))
  exact (mapTwo (Library.Partial.Walk.run true) (.refl _) (.conjRight (Env.extendEq false y i))).eqTrans
    (body.eqTrans (mapTwo (Library.Partial.Walk.run true) (.refl _)
      (Proof.conjRight (Env.extendEq false v j)).symmEq))

def pairInvariant (old : Proof Δ (invariantAt N p s log key t h v m y
    (joinCode 9 a b) (joinCode 9 f g) x c)) :
    Proof Δ (.conj (invariantAt N p s log key t h v m y a f (lhs x) (lhs c))
      (invariantAt N p s log key t h v m y b g (rhs x) (rhs c))) := by
  have step := Proof.conjRight (pairWalk (Proof.conjLeft old))
  have bounds := Cert.componentBounds (Δ := Δ) f g
  have compat := Cert.ordered (Proof.conjLeft (comparison old))
  have nums := arithmeticPair (Proof.conjRight (comparison old))
  exact .conjIntro (.conjIntro (.conjLeft step)
    (.conjIntro (extendBound (paid old) (.conjLeft bounds)) (.conjIntro (.conjLeft compat) (.conjLeft nums))))
    (.conjIntro (.conjRight step)
    (.conjIntro (extendBound (paid old) (.conjRight bounds)) (.conjIntro (.conjRight compat) (.conjRight nums))))

def objectInvariant (old : Proof Δ (invariantAt N p s log key t h v m y (tagTerm 10 f) (tagTerm 10 g) x c))
    (ticket : Proof Δ (Mixed.ticket N p s key r t)) :
    Proof Δ (invariantAt N p s log key t (push .zero h)
      (Env.extended false v (lhs (sent (origin t) x))) (push (lhs x) m)
      (Env.extended false y (lhs x)) f g (rhs x) (lhs c)) := by
  have step := objectWalk (Proof.conjLeft old) ticket
  exact .conjIntro (.conjRight (.conjRight (.conjRight step)))
    (.conjIntro (replaceBound (.refl _) (Denials.binderRank 0 g) (paid old))
      (.conjIntro (Signature.unbind (.conjLeft (comparison old)))
        (arithmeticObject _ _ (.conjRight (comparison old)))))

def numberInvariant (old : Proof Δ (invariantAt N p s log key t h v m y (tagTerm 11 f) (tagTerm 11 g) x c)) :
    Proof Δ (invariantAt N p s log key t h (Env.extended true v (lhs x)) m
      (Env.extended true y (lhs x)) f g (rhs x) (lhs c)) :=
  .conjIntro (.conjRight (numberWalk (.conjLeft old)))
    (.conjIntro (replaceBound (.refl _) (Denials.binderRank 1 g) (paid old))
      (.conjIntro (Signature.unbindNumber (.conjLeft (comparison old)))
        (Fusion.Form.openBoth _ (.conjRight (comparison old)))))
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
