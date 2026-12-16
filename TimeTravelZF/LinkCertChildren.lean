import TimeTravelZF.LinkCertCarry

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
def joinF (f h : Term n) := tagTerm 9 (pair f h)

def childrenAt (ok : Proof Δ (valid s w (joinF f h) x c)) :
    Proof Δ (.conj (.eq x (evidencePair (fst (tl x)) (snd (tl x))))
      (.conj (valid s w f (fst (tl x)) (lhs c)) (valid s w h (snd (tl x)) (rhs c)))) := by
  have e := split ok
  exact .conjIntro (.conjLeft e) (.conjIntro
    (relabel (pairFields.left _ _) (.refl _) (.conjLeft (.conjRight e)))
    (relabel (pairFields.right _ _) (.refl _) (.conjRight (.conjRight e))))

def sentPair (j f h x a b : Term n) :=
  pairTree f h (sent j (fst (tl x))) (sent j (snd (tl x))) a b

def assemble (j : Term n) (eq : Proof Δ (.eq x (evidencePair (fst (tl x)) (snd (tl x)))))
    (A : Proof Δ (valid s (pair log k) f (sent j (fst (tl x))) a))
    (B : Proof Δ (valid s (pair log k) h (sent j (snd (tl x))) b)) :
    Proof Δ (valid s (pair log k) (joinF f h) (sent j x) (sentPair j f h x a b)) :=
  relabel (.refl _) ((mapTwo sendCode eq (.refl (.unary .succ j))).eqTrans
    (sendPair _ _ _)).symmEq (combine A B)

def leafPair (a u j f h x c : Term n) :=
  sentPair j f h x (sentLeaf a u j f (fst (tl x)) (lhs c))
    (sentLeaf a u j h (snd (tl x)) (rhs c))

variable {key other f' h' : Term n}

def carryPair (call : Proof Δ (Denials.usable N p s y z j a d u v key other l))
    (old : Proof Δ (valid (world N p s) (pair log k) (joinF f h) x c))
    (bound : Proof Δ (Internal.lower (Denials.rank other) (Denials.rank (joinF f h))))
    (left : Proof Δ (compatible f f')) (right : Proof Δ (compatible h h'))
    (noL : Proof Δ (Formula.eq (hd f') (.numeral 9)).neg)
    (noR : Proof Δ (Formula.eq (hd h') (.numeral 9)).neg) :
    Proof Δ (valid (world N p (result s a d u v j z)) (pair log k) (joinF f' h')
      (sent j x) (leafPair a u j f' h' x c)) := by
  have rows := childrenAt old
  have limits := componentBounds (Δ := Δ) f h
  exact assemble j (.conjLeft rows)
    (carryLeaf call (.conjLeft (.conjRight rows)) (extendBound bound (.conjLeft limits)) left noL)
    (carryLeaf call (.conjRight (.conjRight rows)) (extendBound bound (.conjRight limits)) right noR)

def selectedCert (old : Proof Δ (covers s w ctx xs kids)) (hit : Proof Δ (mem ctx f)) :
    Proof Δ (valid s w f (pick ctx xs f) (pick ctx kids f)) :=
  relabel (.refl _) (getEq (Proof.conjLeft (select old hit))) (lookup old hit)
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
