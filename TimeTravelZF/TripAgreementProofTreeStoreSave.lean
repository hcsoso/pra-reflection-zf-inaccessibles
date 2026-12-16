import TimeTravelZF.TripAgreementProofTreeStoreArchive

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

open Exit (neg)
open Inputs (pick)

def append (old : Proof Δ (valid N p s log stack trees))
    (live : Proof Δ (tail N p s log w u ctx xs cs ms)) (orig j v pc l ann refs : Term n) :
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
    (data : Proof Δ (checks N p s log w ctx xs cs)) (link : Proof Δ (Context.linked ctx cs ms)) :
    Proof Δ (valid N p (Exit.dst N s g) (Links.add N s g f ctx pc w xs l ann refs log)
      (snoc stack ms) (snoc trees cs)) :=
  append (draw (Anchor.index s g) (.numeral 2) old) (.conjIntro (Move.save g data) link)
    f (Exit.markIndex N s g) (Birth.fresh N (Exit.start N s g)) pc l ann refs

def state (N p s log stack trees y ctx xs ann refs ms cs : Term n) :=
  Formula.conj (Pages.state N p s log stack y ctx xs ann refs ms)
    (.conj (valid N p s log stack trees) (.conj (checks N p s log y ctx xs cs)
      (Context.linked ctx cs ms)))

def start (N p s y : Term n) :
    Proof Δ (state N p s .zero .zero .zero y .zero .zero .zero .zero .zero .zero) :=
  .conjIntro (Pages.start _ _ _ _) (.conjIntro (initial _ _ _)
    (.conjIntro (Context.empty _ _ _ _ _) Context.linkedEmpty))

def atRestriction (old : Proof Δ (state N p s log stack trees y ctx xs ann refs ms cs))
    (sub : Proof Δ (Travel.sub h ctx)) :
    Proof Δ (state N p s log stack trees y h (Reindex.subset ctx h xs) (Reindex.subset ctx h ann)
      (Reindex.subset ctx h refs) (Reindex.subset ctx h ms) (Reindex.subset ctx h cs)) :=
  .conjIntro (Pages.atRestriction (.conjLeft old) sub) (.conjIntro (.conjLeft (.conjRight old))
    (.conjIntro (Context.keep (.conjLeft (.conjRight (.conjRight old))) sub)
      (Context.linkedKeep (.conjRight (.conjRight (.conjRight old))) sub)))
end Store
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
