import TimeTravelZF.TripAgreementScopedPresentation

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Scoped
open Rename.Embed (embedded)
variable {E : Formula n}
open Archive.Links.Cert.Vault.Special.Support.Check
open Archive.Links.Cert.Vault.Special.Mixed (boardFor)
open Joint (valid)
open Rename.Embed (embedded)
open Archive.Links (pointsTo)
open Origin (insMatrix colMatrix)
variable {book log vault shelf labels : Term n}

def colPresentation (sc : Proof Δ (Scope.shape w))
    (tag : Proof Δ (.eq (which w) (.numeral 5))) :
    let arg := Scope.bodyOf w
    Presentation Δ (size (Env.obj w)) (Origin.colHole (fst arg) (snd arg)) := by
  let arg := Scope.bodyOf w
  let l := size (Scope.argsOf w)
  have len : Proof Δ (.eq (size (Env.obj w)) (.unary .succ l)) :=
    (mapOne Lists.size (PairRange.nonempty (Proof.conjLeft sc)).symmEq).eqTrans (sizeCons _ _)
  have form := Proof.conjRight (Proof.conjRight (Proof.conjRight sc))
  have fit := Proof.impElim (Proof.conjRight (Proof.conjRight (Proof.conjRight form))) tag
  have ix := Proof.conjLeft (Proof.conjRight fit)
  have A := member (replaceBound (.refl _) (mapOne .succ (Relabel.plusTwo (fst arg)).symmEq)
    (incBound (incBound ix)))
  have M := matrix (Proof.conjRight (Proof.conjRight fit))
  have I := member (incBound (incBound (incBound (fitOfGap (zeroAdd (Δ := Δ) l)))))
  have P := (A.join (M.bind.join (I.join M).bind.neg)).bind
  exact ⟨P.code,liveEq (mapTwo scopedZF len.symmEq (.refl _)) P.scope,P.eq⟩

def fullCollection (state : Origin.State Δ N p s book log vault shelf labels)
    (hit : Proof Δ (pointsTo log k f t r)) (tag : Proof Δ (tagged t 5))
    (ok : Proof Δ (Mixed.ready s t h (Env.obj (Annotation.frame t)) m)) :
    let arg := Scope.bodyOf (Annotation.frame t)
    let hole := Origin.colHole (fst arg) (snd arg)
    Proof Δ (valid hole hole (boardFor s t) (Env.obj (Annotation.frame t)) (Reverse.rightEnv t m)) :=
  (colPresentation (state.collection hit tag).1.frame (.conjRight tag)).check
    (Rows.deliver _ _ _ (.conjLeft (.conjLeft ok)))
end Scoped
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
