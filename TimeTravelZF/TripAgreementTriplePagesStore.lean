import TimeTravelZF.TripAgreementTriplePagesTest

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Track.Batch
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Inputs.Archive.Links.Cert.Vault.Special
open Exit Reindex Lowering Placement Funding Annotation
open Vault.Correspondence (agreement)
variable {ctx xs ann refs ms log : Term n}
namespace Pages
variable {stack pc orig : Term n}

def valid (N p s log stack : Term n) :=
  Formula.conj (.eq (size log) (size stack)) (Entries.allAt inspect log (config N p s log stack))

def initial (N p s : Term n) : Proof Δ (valid N p s .zero .zero) :=
  .conjIntro (.refl _) (Entries.nil _ _)

def changePackets {test : Program 2} (e : Proof Δ (.eq ms t))
    (old : Proof Δ (aligned test b ctx xs ms)) : Proof Δ (aligned test b ctx xs t) :=
  .conjIntro (.conjLeft old) (.conjIntro ((mapOne Lists.size e.symmEq).eqTrans
    (.conjLeft (.conjRight old))) ((mapTwo (Inputs.check (Inputs.inspect test)) (.refl _)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) (mapTwo .pairCode
        (.refl _) e.symmEq)))).eqTrans (.conjRight (.conjRight old))))

def assign (hit : Proof Δ (Travel.slot stack k ms))
    (rows : Proof Δ (allRows N p (view s u) log w (Env.obj w) ctx xs ann refs ms)) :
    Proof Δ (condition N p s log stack k w u ctx xs ann refs) := by
  have e := (Inputs.value hit).symmEq
  exact .conjIntro (hit.eqTrans (mapOne .succ e)) (.conjIntro (changePackets e (.conjLeft rows))
    (.conjIntro (changePackets e (.conjLeft (.conjRight rows)))
      (changePackets e (.conjRight (.conjRight rows)))))

def evolve (old : Proof Δ (valid N p s log stack))
    (step : ∀ {Γ : List (Formula n)} {u w ctx xs ann refs ms : Term n},
      Proof Γ (allRows N p (view s u) log w (Env.obj w) ctx xs ann refs ms) →
      Proof Γ (allRows N p (view b u) log w (Env.obj w) ctx xs ann refs ms)) :
    Proof Δ (valid N p b log stack) := by
  refine .conjIntro (.conjLeft old) (Entries.move (.conjRight old) ?_)
  intro Γ x h
  have e := Support.Check.unpackRow (Δ := Γ) x
  have prior := decode ((mapTwo inspect e (.refl (config N p s log stack))).eqTrans h)
  exact (mapTwo inspect e.symmEq (.refl _)).eqTrans
    (encode _ _ _ _ _ (.conjIntro (.conjLeft prior) (step (.conjRight prior))))

def draw (x k : Term n) (old : Proof Δ (valid N p s log stack)) :
    Proof Δ (valid N p (output N s x k) log stack) :=
  evolve old (fun h => drawSaved x k h)

def trip (a d b v j z : Term n) (old : Proof Δ (valid N p s log stack)) :
    Proof Δ (valid N p (result s a d b v j z) log stack) :=
  evolve old (fun h => tripSaved a d b v j z h)

def preserve (y ms : Term n) (h : Proof Δ (Entries.valid inspect (config N p s log stack) x)) :
    Proof Δ (Entries.valid inspect (config N p s (snoc log y) (snoc stack ms)) x) := by
  have e := Support.Check.unpackRow (Δ := Δ) x
  have prior := decode ((mapTwo inspect e (.refl (config N p s log stack))).eqTrans h)
  exact (mapTwo inspect e.symmEq (.refl _)).eqTrans (encode _ _ _ _ _
    (assign (Birth.keep ms (.conjLeft prior)) (appendAll y (.conjRight prior))))

def store (g f pc l : Term n) (old : Proof Δ (valid N p s log stack))
    (live : Proof Δ (allRows N p s log w (Env.obj w) ctx xs ann refs ms)) :
    Proof Δ (valid N p (Exit.dst N s g) (Links.add N s g f ctx pc w xs l ann refs log)
      (snoc stack ms)) := by
  let y := History.item (size log) f (Links.label N s g pc w l) (Exit.page N s g) ctx xs ann refs
  have len := Proof.conjLeft old
  have slot := (mapTwo Lists.lookup (.refl (snoc stack ms)) len).eqTrans (Birth.last stack ms)
  have prev := draw (index s g) (.numeral 2) old
  exact .conjIntro ((Birth.length _ _).eqTrans ((mapOne .succ len).eqTrans (Birth.length _ _).symmEq))
    (Entries.append (Entries.move (.conjRight prev) (fun h => preserve y ms h))
      (encode f (markIndex N s g) (Birth.fresh N (Exit.start N s g)) pc l
        (assign slot (appendAll y (saveRows g live)))))

def fetch (old : Proof Δ (valid N p s log stack)) (hit : Proof Δ (pointsTo log (size log) f t r)) :
    Proof Δ (allRows N p (view s (Annotation.page t)) log (Annotation.frame t)
      (Env.obj (Annotation.frame t)) (Links.context r) (Annotation.deps t) (notes r) (children r)
      (Env.get stack (number r))) := by
  have h := Entries.get (Proof.conjRight old) (Proof.conjLeft (Proof.conjRight hit))
  exact .conjRight (decode (k := number r) (orig := sourceF r) (j := origin t)
    (v := Annotation.pivot t) (pc := counter t) (l := Annotation.left t) h)
end Pages
end Track.Batch

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
