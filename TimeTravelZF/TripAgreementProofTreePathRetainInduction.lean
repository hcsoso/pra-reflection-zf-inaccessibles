import TimeTravelZF.TripAgreementProofTreePathRetainDispatch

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
namespace Path
open PairRange

namespace Retain

open RebuildRows Library.Encode Source.Quote ObjectWalk Occurrence Library.Partial
variable {key H out : Term n} {rev : Bool} {op : Program 2}

def prove (ih : Proof Δ (below (test rev op) H (context N p s log key r) (addr H d i)))
    (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))) :
    Proof Δ (query (test rev op) H (context N p s log key r) d i) := by
  let A := allowed H d i c
  let B := direction rev op t h v f y g
  let C := valid N p s log y g x c
  have F : Frame rev op (C :: B :: A :: Δ) H r d i N p s log key t v f x c h m y g :=
    ⟨PRA.under C (PRA.under B (PRA.under A ih)),PRA.under C (PRA.under B (PRA.under A e)),
      .logical (.premise (.succ (.succ .zero)))⟩
  exact submit e (.impIntro (.impIntro (.impIntro (dispatch F
    (.conjIntro (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))))

def inductionStep (rev : Bool) (op : Program 2) : Step (test rev op) := by
  intro n Γ H z d i ih
  have e := mapTwo .pairCode (Proof.refl (Δ := Γ) H) (Copy.restore z)
  have previous := (mapTwo (Inputs.check (guarded (test rev op))) (.refl _) e.symmEq).eqTrans ih
  exact (mapTwo (test rev op) (.refl _) e).eqTrans (prove previous (Copy.unpack _))

/-- The induction is on numerical path addresses in PRA. No external
well-formedness hypothesis on the proof code is needed. -/
def rebuildValid (dir : Proof Δ (direction rev op t h v f y g))
    (old : Proof Δ (valid N p s log y g x c)) :
    Proof Δ (valid N p s log v f x (rebuild t v f x c h y g)) := by
  let r := pack t v f x c h .zero y g
  have law := extract (initial (Δ := Δ) (inductionStep rev op) c (context N p s log .zero r))
    (atRoot branch r)
  exact .impElim (.impElim (.impElim law (root c)) dir) old

def liftTree (g y a x c : Term n) :=
  rebuild (pair g .zero) (Env.extended false y a) (.unary Commute.targetLift g) x c g y g

def restoreTree (g b y z x c : Term n) :=
  rebuild (pair g b) (Env.extended false y (.binary objectAt y b)) g x c g y z

def liftValid (a : Term n) (old : Proof Δ (valid N p s log y g x c)) :
    Proof Δ (valid N p s log (Env.extended false y a) (.unary Commute.targetLift g) x
      (liftTree g y a x c)) :=
  rebuildValid (startLift g y a) old

def restoreValid (live : Proof Δ (inRange (Env.obj y) b)) (prem : Proof Δ (.eq z (Inst.result g b)))
    (old : Proof Δ (valid N p s log y z x c)) :
    Proof Δ (valid N p s log (Env.extended false y (.binary objectAt y b)) g x
      (restoreTree g b y z x c)) :=
  rebuildValid (startRestore live prem) old

end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
