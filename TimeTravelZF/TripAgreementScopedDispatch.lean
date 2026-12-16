import TimeTravelZF.TripAgreementScopedInsertion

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

open Archive.Links (sourceF)

def dispatch (sc : Proof Δ (Scope.shape w))
    (info : Proof Δ (Origin.fact N labels f (which w) (Scope.bodyOf w) (Scope.argsOf w) k))
    (rows : Proof Δ (Rows.done s h (Env.obj w) y)) :
    Proof Δ (valid f f s (Env.obj w) y) := by
  have form := Proof.conjRight (Proof.conjRight (Proof.conjRight sc))
  have data := Proof.conjRight form
  have src := Proof.conjRight info
  let P := Formula.eq (which w) (.numeral 3)
  let Q := Formula.eq (which w) (.numeral 4)
  let R := Formula.eq (which w) (.numeral 5)
  let T := Formula.imp Q.neg R
  refine casesOf (P := P) (Q := T) (.conjLeft form) ?_
    (casesOf (P := Q) (Q := R) (.logical (.premise .zero)) ?_ ?_)
  · have one := Proof.impElim (PRA.under P (.conjLeft data)) assumeEq
    have eq := Proof.conjLeft (Proof.impElim (PRA.under P (.conjLeft src)) assumeEq)
    have h := PRA.under P sc
    exact equality eq (((firstMember h).join (insPresentation h one).neg).bind.check (PRA.under _ rows))
  · have one := Proof.impElim (PRA.under Q (PRA.under T (.conjLeft (.conjRight data)))) assumeEq
    have eq := Proof.conjLeft (Proof.impElim (PRA.under Q (PRA.under T (.conjLeft (.conjRight src)))) assumeEq)
    have h := PRA.under Q (PRA.under T sc)
    have A := firstMember h
    exact equality eq (changeOrder
      ((A.join ((insPresentation h one).join A.neg)).bind.check (PRA.under _ (PRA.under _ rows))))
  · have eq := Proof.conjLeft (Proof.impElim
      (PRA.under R (PRA.under T (.conjRight (.conjRight src)))) assumeEq)
    exact equality eq ((colPresentation (PRA.under _ (PRA.under _ sc)) assumeEq).check
      (PRA.under _ (PRA.under _ rows)))

def archived (state : Origin.State Δ N p s book log vault shelf labels)
    (hit : Proof Δ (pointsTo log k f t r)) (addr : Proof Δ (.eq (Annotation.left t) .zero))
    (rows : Proof Δ (Rows.onNote s t h (Env.obj (Annotation.frame t)) m)) :
    Proof Δ (valid (sourceF r) (sourceF r) (boardFor s t)
      (Env.obj (Annotation.frame t)) (Reverse.rightEnv t m)) :=
  dispatch (Scope.shapeAt state.archive hit addr)
    (.conjRight (Origin.fetch state.trace.rows hit addr)) (Rows.returnNote rows)
end Scoped
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
