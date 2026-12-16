import TimeTravelZF.TripAgreementProofTreeGuardArchive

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
namespace Guard
open Context (checks)
open Cert.Vault.Special
open Annotation (origin counter)
open Track.Batch
variable {ctx xs cs stack trees ms ann refs pc orig : Term n}

def append (old : Proof Δ (valid N p s log stack trees))
    (live : Proof Δ (tail N p s log w u ctx xs cs)) (orig j v pc l ann refs : Term n) :
    let item := Mixed.item (size log) orig j v pc l w u ctx xs ann refs
    Proof Δ (valid N p s (snoc log item) (snoc stack ms) (snoc trees cs)) := by
  let item := Mixed.item (size log) orig j v pc l w u ctx xs ann refs
  have L := Proof.conjLeft old
  have B := Proof.conjLeft (Proof.conjRight old)
  have pkt := (mapTwo Lists.lookup (.refl (snoc stack ms)) L).eqTrans (Birth.last stack ms)
  have cert := (mapTwo Lists.lookup (.refl (snoc trees cs)) B).eqTrans (Birth.last trees cs)
  exact .conjIntro ((Birth.length _ _).eqTrans ((mapOne .succ L).eqTrans (Birth.length _ _).symmEq))
    (.conjIntro ((Birth.length _ _).eqTrans ((mapOne .succ B).eqTrans (Birth.length _ _).symmEq))
      (Entries.append (Entries.move (.conjRight (.conjRight old)) (fun h => preserve item ms cs h))
        (encode _ _ _ _ _ (assign pkt cert
          (.conjIntro (Move.append item (.conjLeft live)) (.conjRight live))))))

def store (g f pc l ann refs : Term n) (old : Proof Δ (valid N p s log stack trees))
    (data : Proof Δ (checks N p s log w ctx xs cs)) (ms : Term n)
    (check : Proof Δ (Depth.Inspect.aligned s ctx xs cs)) :
    Proof Δ (valid N p (Exit.dst N s g) (Links.add N s g f ctx pc w xs l ann refs log)
      (snoc stack ms) (snoc trees cs)) :=
  append (draw (Anchor.index s g) (.numeral 2) old) (.conjIntro (Move.save g data) (Depth.Transport.save g data check))
    f (Exit.markIndex N s g) (Birth.fresh N (Exit.start N s g)) pc l ann refs


def state (N p s log stack trees ctx xs cs : Term n) :=
  Formula.conj (valid N p s log stack trees) (Depth.Inspect.aligned s ctx xs cs)

def start (N p s : Term n) : Proof Δ (state N p s .zero .zero .zero .zero .zero .zero) :=
  .conjIntro (initial _ _ _) (Depth.Inspect.empty _)

def restrict (old : Proof Δ (state N p s log stack trees ctx xs cs))
    (sub : Proof Δ (Travel.sub h ctx)) :
    Proof Δ (state N p s log stack trees h (Reindex.subset ctx h xs) (Reindex.subset ctx h cs)) :=
  .conjIntro (.conjLeft old) (Depth.Inspect.keep (.conjRight old) sub)

def advance (x k : Term n) (old : Proof Δ (state N p s log stack trees ctx xs cs))
    (rows : Proof Δ (checks N p s log w ctx xs cs)) :
    Proof Δ (state N p (output N s x k) log stack trees ctx xs cs) :=
  .conjIntro (draw _ _ (.conjLeft old)) (Depth.Transport.draw x k rows (.conjRight old))
end Guard
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
