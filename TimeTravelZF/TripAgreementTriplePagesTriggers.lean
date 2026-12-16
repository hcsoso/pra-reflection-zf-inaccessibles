import TimeTravelZF.TripAgreementTriplePagesSteps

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

open Support (clock)
open Support.Check.Origin (leftHole rightHole colHole)

/-- A trigger saves an empty tail. The empty list still occupies
one slot, so subsequent ordinary references keep their indices. -/
def trigger (x f w : Term n) (old : Proof Δ (state N p s log stack y ctx xs ann refs ms)) :
    Proof Δ (state N p (post N s x .zero) (Mixed.after N s x log f w)
      (snoc stack .zero) y ctx xs ann refs ms) := by
  let q := originAt N s x
  let entry := Mixed.entryAt N s x log f w
  have prev := draw x (.numeral 2) (Proof.conjLeft old)
  have len := Proof.conjLeft prev
  have slot := (mapTwo Lists.lookup (.refl (snoc stack .zero)) len).eqTrans (Birth.last stack .zero)
  refine .conjIntro (.conjIntro
    ((Birth.length _ _).eqTrans ((mapOne .succ len).eqTrans (Birth.length _ _).symmEq))
    (Entries.append (Entries.move (.conjRight prev) (fun h => preserve entry .zero h)) ?_))
    (appendAll entry (drawAll x .one (.conjRight old)))
  exact encode f (count q) (fresh N q) .zero .zero (assign slot (Batch.empty _ _ _ _ _ _))

def atInsertion (x y c : Term n) (old : Proof Δ (state N p s log stack w ctx xs ann refs ms)) :
    let h := clock s
    let u := output N s x (.numeral 2)
    let v := post N u y .zero
    let L := frameAt w (count s) h c 3 1
    let R := frameAt w (count s) h c 4 1
    let logL := Mixed.after N u y log (leftHole c) L
    let logR := Mixed.after N v y logL (rightHole c) R
    Proof Δ (state N p (post N v y .zero) logR (snoc (snoc stack .zero) .zero)
      w ctx xs ann refs ms) :=
  trigger _ _ _ (trigger _ _ _ (.conjIntro (draw x (.numeral 2) (.conjLeft old))
    (drawAll x .one (.conjRight old))))

def atCollection (x a c : Term n) (old : Proof Δ (state N p s log stack w ctx xs ann refs ms)) :
    let h := clock s
    let u := output N s x (.numeral 4)
    let fr := frameAt w (count s) h (pair a c) 5 5
    let log' := Mixed.after N u x log (colHole a c) fr
    Proof Δ (state N p (post N u x .zero) log' (snoc stack .zero) w ctx xs ann refs ms) :=
  trigger _ _ _ (.conjIntro (draw x (.numeral 4) (.conjLeft old))
    (drawAll x (.numeral 3) (.conjRight old)))

def atRestriction (old : Proof Δ (state N p s log stack w ctx xs ann refs ms))
    (sub : Proof Δ (Travel.sub h ctx)) :
    Proof Δ (state N p s log stack w h (Reindex.subset ctx h xs) (Reindex.subset ctx h ann)
      (Reindex.subset ctx h refs) (Reindex.subset ctx h ms)) :=
  .conjIntro (.conjLeft old) (Batch.restrict (.conjRight old) sub)
end Pages
end Track.Batch

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
