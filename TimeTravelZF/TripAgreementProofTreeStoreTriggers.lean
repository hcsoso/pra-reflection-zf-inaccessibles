import TimeTravelZF.TripAgreementProofTreeStoreCut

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
namespace Store
open Context (checks)
open Cert.Vault.Special
open Annotation (origin counter)
open Track.Batch
variable {ctx xs cs stack trees ms ann refs pc orig : Term n}
open Exit Reindex Lowering Placement Funding Annotation

open Support (clock)
open Support.Check.Origin (leftHole rightHole colHole)

def advance (x k : Term n) (old : Proof Δ (state N p s log stack trees y ctx xs ann refs ms cs)) :
    Proof Δ (state N p (output N s x (.unary .succ k)) log stack trees y ctx xs ann refs ms cs) :=
  .conjIntro (.conjIntro (Pages.draw x _ (.conjLeft (.conjLeft old)))
    (drawAll x k (.conjRight (.conjLeft old))))
    (.conjIntro (draw x _ (.conjLeft (.conjRight old)))
      (.conjIntro (Move.draw x k (.conjLeft (.conjRight (.conjRight old))))
        (.conjRight (.conjRight (.conjRight old)))))

def trigger (x f w : Term n) (old : Proof Δ (state N p s log stack trees y ctx xs ann refs ms cs)) :
    Proof Δ (state N p (post N s x .zero) (Mixed.after N s x log f w)
      (snoc stack .zero) (snoc trees .zero) y ctx xs ann refs ms cs) := by
  let q := originAt N s x
  have data := Proof.conjRight old
  exact .conjIntro (Pages.trigger x f w (.conjLeft old))
    (.conjIntro (append (draw x (.numeral 2) (.conjLeft data))
      (w := w) (u := snd (roof N q)) (.conjIntro (Context.empty _ _ _ _ _) Context.linkedEmpty)
      f (count q) (fresh N q) .zero .zero .zero .zero)
      (.conjIntro (Move.append (Mixed.entryAt N s x log f w) (Move.draw x .one (.conjLeft (.conjRight data))))
        (.conjRight (.conjRight data))))

def atInsertion (x y c : Term n) (old : Proof Δ (state N p s log stack trees w ctx xs ann refs ms cs)) :
    let h := clock s
    let u := output N s x (.numeral 2)
    let v := post N u y .zero
    let L := frameAt w (count s) h c 3 1
    let R := frameAt w (count s) h c 4 1
    let logL := Mixed.after N u y log (leftHole c) L
    let logR := Mixed.after N v y logL (rightHole c) R
    Proof Δ (state N p (post N v y .zero) logR (snoc (snoc stack .zero) .zero) (snoc (snoc trees .zero) .zero)
      w ctx xs ann refs ms cs) :=
  trigger _ _ _ (trigger _ _ _ (advance x .one old))

def atCollection (x a c : Term n) (old : Proof Δ (state N p s log stack trees w ctx xs ann refs ms cs)) :
    let h := clock s
    let u := output N s x (.numeral 4)
    let fr := frameAt w (count s) h (pair a c) 5 5
    let log' := Mixed.after N u x log (colHole a c) fr
    Proof Δ (state N p (post N u x .zero) log' (snoc stack .zero) (snoc trees .zero) w ctx xs ann refs ms cs) :=
  trigger _ _ _ (advance x (.numeral 3) old)
end Store
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
