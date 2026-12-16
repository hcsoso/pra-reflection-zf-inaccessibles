import TimeTravelZF.TripAgreementProofTreeReframeInduction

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
namespace Reframe
open Context (owner equalEnv)
open Move (form proofAt)

open Context (usable useExact)
variable {ctx xs cs : Term n}

def select (old : Proof Δ (Context.checks N p s log y ctx xs cs)) (hit : Proof Δ (mem ctx f)) :
    Proof Δ (valid N p s log y f (pick ctx xs f) (run y (pick ctx cs f))) :=
  exactFrame (Context.select old hit)

def join (z : Term n) (left : Proof Δ (usable N p s log y f x a))
    (right : Proof Δ (usable N p s log y g w b)) :
    let F := joinCode 9 f g
    let X := evidencePair x w
    Proof Δ (usable N p s log y F X (node (header F X y z) (run y a) (run y b))) :=
  useExact (combine z (exactFrame left) (exactFrame right))

def bindObject (z : Term n) (self : Proof Δ (agrees s t t))
    (body : Proof Δ (usable N p s log (Env.extended false y t) f x a)) :
    let F := tagTerm 10 f
    let X := tagTerm 3 (pair t x)
    Proof Δ (usable N p s log y F X
      (node (header F X y z) (run (Env.extended false y t) a) .zero)) :=
  useExact (packObject z .zero self (exactFrame body))

def bindNumber (z : Term n) (body : Proof Δ (usable N p s log (Env.extended true y t) f x a)) :
    let F := tagTerm 11 f
    let X := tagTerm 4 (pair t x)
    Proof Δ (usable N p s log y F X
      (node (header F X y z) (run (Env.extended true y t) a) .zero)) :=
  useExact (packNumber z .zero (exactFrame body))

def splitPair (old : Proof Δ (usable N p s log y (joinCode 9 f g) x c)) :
    Proof Δ (.conj (.eq x (evidencePair (lhs x) (rhs x)))
      (.conj (usable N p s log y f (lhs x) (lhs c))
        (usable N p s log y g (rhs x) (rhs c)))) := by
  have kids := ProofTree.split (d := pair f g) (Proof.conjLeft old)
  have eq := Proof.conjRight old
  exact .conjIntro (.conjLeft kids) (.conjIntro
    (Context.changeEnv eq (useExact (relabel (.refl _) (pairFields.left _ _) (.refl _)
      (.conjLeft (.conjRight kids)))))
    (Context.changeEnv eq (useExact (relabel (.refl _) (pairFields.right _ _) (.refl _)
      (.conjRight (.conjRight kids))))))

def extendEnv (num : Bool) (v : Term n) (e : Proof Δ (equalEnv w y)) :
    Proof Δ (equalEnv (Env.extended num w v) (Env.extended num y v)) := by
  have a := Env.extendEq (Δ := Δ) num w v
  have b := Env.extendEq (Δ := Δ) num y v
  refine .conjIntro ((Proof.conjLeft a).eqTrans (Proof.eqTrans ?_ (Proof.conjLeft b).symmEq))
    ((Proof.conjRight a).eqTrans (Proof.eqTrans ?_ (Proof.conjRight b).symmEq))
  · cases num
    · exact mapTwo .nodeCode (.refl _) (.conjLeft e)
    · exact .conjLeft e
  · cases num
    · exact .conjRight e
    · exact mapTwo .nodeCode (.refl _) (.conjRight e)

def openObject (old : Proof Δ (usable N p s log y (tagTerm 10 f) x c)) :
    Proof Δ (.conj (.eq x (tagTerm 3 (pair (lhs x) (rhs x))))
      (.conj (agrees s (lhs x) (lhs x))
        (usable N p s log (Env.extended false y (lhs x)) f (rhs x) (lhs c)))) := by
  have h := ProofTree.object (Proof.conjLeft old)
  exact .conjIntro (.conjLeft h) (.conjIntro (.conjLeft (.conjRight h))
    (Context.changeEnv (extendEnv false _ (.conjRight old)) (useExact (.conjRight (.conjRight h)))))

def openNumber (old : Proof Δ (usable N p s log y (tagTerm 11 f) x c)) :
    Proof Δ (.conj (.eq x (tagTerm 4 (pair (lhs x) (rhs x))))
      (usable N p s log (Env.extended true y (lhs x)) f (rhs x) (lhs c))) := by
  have h := ProofTree.number (Proof.conjLeft old)
  exact .conjIntro (.conjLeft h)
    (Context.changeEnv (extendEnv true _ (.conjRight old)) (useExact (.conjRight h)))
end Reframe
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
