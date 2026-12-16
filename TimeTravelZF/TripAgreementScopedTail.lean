import TimeTravelZF.TripAgreementScopedRows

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

def tailRead (L : Proof Δ (.eq x (push a p))) (R : Proof Δ (.eq y (push b q)))
    (old : Proof Δ (Rows.done s g x y)) (lt : Proof Δ (inRange p i)) :
    Proof Δ (agrees s (Env.get p i) (Env.get q i)) := by
  have e := (mapOne Lists.size L).eqTrans (sizeCons a p)
  have high := replaceBound (e.symmEq.eqTrans (.conjLeft old)) (.refl _) (incBound lt)
  exact Occurrence.transport ((mapTwo getDefault L (.refl _)).eqTrans (Env.next _ _ _))
    ((mapTwo getDefault R (.refl _)).eqTrans (Env.next _ _ _)) (Rows.recovered old high)

def tails (L : Proof Δ (.eq x (push a p))) (R : Proof Δ (.eq y (push b q)))
    (old : Proof Δ (Rows.done s g x y)) : Proof Δ (Rows.done s p p q) := by
  have l := (mapOne Lists.size L).eqTrans (sizeCons a p)
  have r := (mapOne Lists.size R).eqTrans (sizeCons b q)
  have e := (Proof.conjLeft (Proof.conjRight old)).eqTrans (Proof.conjLeft old).symmEq
  have len := (predSucc _).symmEq.eqTrans
    ((mapOne .pred (r.symmEq.eqTrans (e.eqTrans l))).eqTrans (predSucc _))
  refine Inputs.build (.refl _) len (.impIntro ?_)
  exact Rows.encode (tailRead (PRA.under _ L) (PRA.under _ R) (PRA.under _ old) assumeEq)

def restored (ok : Proof Δ (Mixed.ready s t h (Env.obj w) m)) (sc : Proof Δ (Scope.shape w)) :
    Proof Δ (Rows.done (boardFor s t) (Scope.argsOf w) (Scope.argsOf w) (tl (Reverse.rightEnv t m))) :=
  tails (PairRange.nonempty (.conjLeft sc)).symmEq (Reverse.splitCaller ok sc)
    (Rows.deliver _ _ _ (.conjLeft (.conjLeft ok)))

def collectInitial (ok : Proof Δ (Mixed.ready s t h (Env.obj (Annotation.frame t)) m))
    (sc : Proof Δ (Scope.shape (Annotation.frame t))) (tag : Proof Δ (.eq (which (Annotation.frame t)) (.numeral 5))) :
    Proof Δ (Reverse.uncompiled s t m) := by
  have form := Proof.conjRight (Proof.conjRight (Proof.conjRight sc))
  have fit := Proof.impElim (Proof.conjRight (Proof.conjRight (Proof.conjRight form))) tag
  exact twice (restored ok sc) (.conjRight (.conjRight fit))
end Scoped
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
