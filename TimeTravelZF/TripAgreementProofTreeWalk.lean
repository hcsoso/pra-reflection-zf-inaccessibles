import TimeTravelZF.TripAgreementProofTreeBuild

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

open Cert Cert.Vault.Special Annotation
open ObjectWalk.Nested (route)
open Track.Batch (noteAt refAt images packet)
variable {key : Term n}

/-- The frame y belongs to the source payload. Frame v is the frame
in which the new proof will be used. -/
def walk (N p s log t h v m y f g x c : Term n) :=
  Formula.conj (valid N p s log y g x c)
    (ObjectWalk.Nested.route s t h (Env.obj v) m (Env.obj y) f g)

theorem freeWalk (N p s log t h v m y f g x c : Term n) :
    QuantifierFree (walk N p s log t h v m y f g x c) :=
  .conj (.conj (.eq _ _) (.eq _ _)) (ObjectWalk.Nested.freeRoute _ _ _ _ _ _ _ _)

def beginWalk (data : Proof Δ (valid N p s log y g x c))
    (call : Proof Δ (Track.caller N p s log f q t r v m g y (Env.obj y))) :
    Proof Δ (walk N p s log t (Env.obj v) v m y f g x c) := by
  have A := Track.read (Proof.conjLeft call)
  exact .conjIntro data (ObjectWalk.Nested.start A.rows (.conjRight (.conjRight (.conjRight call))))

def pairWalk (old : Proof Δ (walk N p s log t h v m y (joinCode 9 a b) (joinCode 9 f g) x c)) :
    Proof Δ (.conj (.eq x (evidencePair (lhs x) (rhs x)))
      (.conj (walk N p s log t h v m y a f (lhs x) (lhs c))
        (walk N p s log t h v m y b g (rhs x) (rhs c)))) := by
  have P := split (d := pair f g) (Proof.conjLeft old)
  have R := ObjectWalk.Nested.both (Proof.conjRight old)
  exact .conjIntro (.conjLeft P) (.conjIntro
    (.conjIntro (relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft (.conjRight P))) (.conjLeft R))
    (.conjIntro (relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight (.conjRight P))) (.conjRight R)))

def replaceBindings (e : Proof Δ (.eq x w)) (old : Proof Δ (ObjectWalk.Nested.ready s u a b h w m)) :
    Proof Δ (ObjectWalk.Nested.ready s u a b h x m) := by
  have A := Proof.conjLeft old
  exact .conjIntro (.conjIntro ((mapOne Lists.size e).eqTrans (.conjLeft A))
    (.conjIntro (.conjLeft (.conjRight A))
      ((mapTwo (Inputs.check (Inputs.inspect ObjectWalk.Nested.test)) (.refl _)
        (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) (mapTwo .pairCode e (.refl _))))).eqTrans
          (.conjRight (.conjRight A)))))
    ((Proof.conjRight old).eqTrans (mapTwo (Lists.transform (.proj 1)) e.symmEq (.refl .one)))

def numberWalk (old : Proof Δ (walk N p s log t h v m y (tagTerm 11 f) (tagTerm 11 g) x c)) :
    Proof Δ (.conj (.eq x (tagTerm 4 (pair (lhs x) (rhs x))))
      (walk N p s log t h (Env.extended true v (lhs x)) m (Env.extended true y (lhs x))
        f g (rhs x) (lhs c))) := by
  have P := number (Proof.conjLeft old)
  have R := ObjectWalk.Nested.number (Proof.conjRight old)
  have e := Proof.conjLeft (Env.extendEq (Δ := Δ) true v (lhs x))
  have A := Proof.conjLeft R
  refine .conjIntro (.conjLeft P) (.conjIntro (.conjRight P) (.conjIntro ?_
    (ObjectWalk.Reverse.resetRight (.conjLeft (Env.extendEq true y (lhs x))) (.conjRight R))))
  exact replaceBindings e A
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
