import TimeTravelZF.TripAgreementProofTreeSend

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
open ObjectWalk (Nested.route)
open Track.Batch (noteAt refAt images packet)
variable {key : Term n}

/-- The root names the actual transmitted payload even when the
constructor proof was assembled from the two transmitted children. -/
def outputNode (t v f x c a b : Term n) :=
  node (header f (sent (origin t) x) v (shiftedPacket t (pointer c))) a b

def replaceNode (eq : Proof Δ (.eq x w))
    (old : Proof Δ (valid N p s log y f w (node (header f w y z) a b))) :
    Proof Δ (valid N p s log y f x (node (header f x y z) a b)) := by
  have e := mapTwo .nodeCode (mapTwo .pairCode (Proof.refl f)
    (mapTwo .pairCode eq (Proof.refl (pair y z)))) (Proof.refl (pair a b))
  exact .conjIntro (rootEq _ _ _ _ _ _)
    ((mapTwo (paramCourse step) e (.refl _)).eqTrans (.conjRight old))

def copiedPair (old : Proof Δ (walk N p s log t h v m y (joinCode 9 a b) (joinCode 9 f g) x c))
    (left : Proof Δ (valid N p (Mixed.boardFor s t) log v a (sent (origin t) (lhs x)) u))
    (right : Proof Δ (valid N p (Mixed.boardFor s t) log v b (sent (origin t) (rhs x)) w)) :
    Proof Δ (valid N p (Mixed.boardFor s t) log v (joinCode 9 a b) (sent (origin t) x)
      (outputNode t v (joinCode 9 a b) x c u w)) := by
  have shape := Proof.conjLeft (pairWalk old)
  have eq := (mapTwo sendCode shape (.refl (.unary .succ (origin t)))).eqTrans (sendPair _ _ _)
  exact replaceNode eq (combine _ left right)

def copiedNumber (old : Proof Δ (walk N p s log t h v m y (tagTerm 11 f) (tagTerm 11 g) x c))
    (body : Proof Δ (valid N p (Mixed.boardFor s t) log (Env.extended true v (lhs x)) f
      (sent (origin t) (rhs x)) u)) :
    Proof Δ (valid N p (Mixed.boardFor s t) log v (tagTerm 11 f) (sent (origin t) x)
      (outputNode t v (tagTerm 11 f) x c u .zero)) := by
  have shape := Proof.conjLeft (numberWalk old)
  have eq := (mapTwo sendCode shape (.refl (.unary .succ (origin t)))).eqTrans (Transport.sendNum _ _ _)
  exact replaceNode eq (packNumber _ _ body)

def copiedObject (old : Proof Δ (walk N p s log t h v m y (tagTerm 10 f) (tagTerm 10 g) x c))
    (ticket : Proof Δ (Mixed.ticket N p s key r t))
    (body : Proof Δ (valid N p (Mixed.boardFor s t) log
      (Env.extended false v (lhs (sent (origin t) x))) f (sent (origin t) (rhs x)) u)) :
    Proof Δ (valid N p (Mixed.boardFor s t) log v (tagTerm 10 f) (sent (origin t) x)
      (outputNode t v (tagTerm 10 f) x c u .zero)) := by
  have H := objectWalk old ticket
  have childEq := Proof.conjLeft (Proof.conjRight H)
  have self := Proof.conjLeft (Proof.conjRight (Proof.conjRight H))
  exact replaceNode (.conjLeft H) (packObject _ _ self (relabel (.refl _) (.refl _) childEq body))
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
