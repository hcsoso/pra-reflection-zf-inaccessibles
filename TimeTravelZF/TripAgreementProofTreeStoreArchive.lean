import TimeTravelZF.TripAgreementProofTreeStoreTest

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

def valid (N p s log stack trees : Term n) :=
  Formula.conj (.eq (size log) (size stack)) (.conj (.eq (size log) (size trees))
    (Entries.allAt inspect log (config N p s log stack trees)))

def initial (N p s : Term n) : Proof Δ (valid N p s .zero .zero .zero) :=
  .conjIntro (.refl _) (.conjIntro (.refl _) (Entries.nil _ _))

def changeTrees (e : Proof Δ (.eq cs t)) (h : Proof Δ (Context.linked ctx cs ms)) :
    Proof Δ (Context.linked ctx t ms) :=
  .conjIntro ((mapOne Lists.size e.symmEq).eqTrans (.conjLeft h))
    (.conjIntro (.conjLeft (.conjRight h)) ((mapTwo (Inputs.check (Inputs.inspect Context.mirror))
      (.refl _) (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
        (mapTwo .pairCode e.symmEq (.refl _))))).eqTrans (.conjRight (.conjRight h))))

def assign (a : Proof Δ (Travel.slot stack k ms)) (b : Proof Δ (Travel.slot trees k cs))
    (rows : Proof Δ (tail N p s log w u ctx xs cs ms)) :
    Proof Δ (condition N p s log stack trees k w u ctx xs) := by
  have e := (Inputs.value a).symmEq
  have d := (Inputs.value b).symmEq
  exact .conjIntro (a.eqTrans (mapOne .succ e)) (.conjIntro (b.eqTrans (mapOne .succ d))
    (.conjIntro (Pages.changePackets d (.conjLeft rows))
      (Pages.changePackets e (changeTrees d (.conjRight rows)))))

def evolve (old : Proof Δ (valid N p s log stack trees))
    (step : ∀ {Γ : List (Formula n)} {u w ctx xs cs : Term n},
      Proof Γ (checks N p (view s u) log w ctx xs cs) →
      Proof Γ (checks N p (view b u) log w ctx xs cs)) :
    Proof Δ (valid N p b log stack trees) := by
  refine .conjIntro (.conjLeft old) (.conjIntro (.conjLeft (.conjRight old))
    (Entries.move (.conjRight (.conjRight old)) ?_))
  intro Γ x h
  have e := Support.Check.unpackRow (Δ := Γ) x
  have prior := decode ((mapTwo inspect e (.refl (config N p s log stack trees))).eqTrans h)
  have r := Proof.conjRight prior
  have tail₀ := Proof.conjRight r
  exact (mapTwo inspect e.symmEq (.refl _)).eqTrans (encode _ _ _ _ _
    (.conjIntro (.conjLeft prior) (.conjIntro (.conjLeft r)
      (.conjIntro (step (.conjLeft tail₀)) (.conjRight tail₀)))))

def draw (x k : Term n) (old : Proof Δ (valid N p s log stack trees)) :
    Proof Δ (valid N p (output N s x k) log stack trees) :=
  evolve old (fun h => Move.drawSaved x k h)

def trip (a d b v j z : Term n) (old : Proof Δ (valid N p s log stack trees)) :
    Proof Δ (valid N p (result s a d b v j z) log stack trees) :=
  evolve old (fun h => Move.tripSaved a d b v j z h)

def preserve (y ms cs : Term n) (h : Proof Δ (Entries.valid inspect (config N p s log stack trees) x)) :
    Proof Δ (Entries.valid inspect (config N p s (snoc log y) (snoc stack ms) (snoc trees cs)) x) := by
  have e := Support.Check.unpackRow (Δ := Δ) x
  have prior := decode ((mapTwo inspect e (.refl (config N p s log stack trees))).eqTrans h)
  have r := Proof.conjRight prior
  have tail₀ := Proof.conjRight r
  exact (mapTwo inspect e.symmEq (.refl _)).eqTrans (encode _ _ _ _ _
    (assign (Birth.keep ms (.conjLeft prior)) (Birth.keep cs (.conjLeft r))
      (.conjIntro (Move.append y (.conjLeft tail₀)) (.conjRight tail₀))))

def fetch (old : Proof Δ (valid N p s log stack trees)) (hit : Proof Δ (pointsTo log (size log) f t r)) :
    Proof Δ (tail N p s log (Annotation.frame t) (Annotation.page t) (Links.context r)
      (Annotation.deps t) (Env.get trees (Links.number r)) (Env.get stack (Links.number r))) := by
  have h := Entries.get (Proof.conjRight (Proof.conjRight old)) (Proof.conjLeft (Proof.conjRight hit))
  exact .conjRight (.conjRight (decode (k := Links.number r) (orig := sourceF r) (j := origin t)
    (v := Annotation.pivot t) (pc := counter t) (l := Annotation.left t) (ann := notes r) (refs := children r) h))
end Store
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
