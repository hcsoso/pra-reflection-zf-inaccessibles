import TimeTravelZF.TripAgreementProofTreePathSealDispatch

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
namespace SealCopy
open Cert (sent)
open Cert.Vault.Special
open Annotation (origin)
open Depth.Ledger
variable {key H out labels : Term n}

open Copy (context rebuildAt unpack)
def prove (ih : Proof Δ (below test H (context N p s log (pair key labels) r) (addr H d i)))
    (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))) :
    Proof Δ (query test H (context N p s log (pair key labels) r) d i) := by
  let A := allowed H d i c
  let B := authorized N p s key t
  let C := invariantAt N p s log key t h v m y f g x c
  have F : Frame (C :: B :: A :: Δ) labels H r d i N p s log key t v f x c h m y g :=
    ⟨PRA.under C (PRA.under B (PRA.under A ih)),PRA.under C (PRA.under B (PRA.under A e)),
      .logical (.premise (.succ (.succ .zero))),.logical (.premise (.succ .zero))⟩
  exact submit e (.impIntro (.impIntro (.impIntro (dispatch F (.logical (.premise .zero))))))


def restore (z : Term n) :
    let k := fst (snd (snd z))
    Proof Δ (.eq z (context (fst (fst z)) (snd (fst z)) (fst (fst (snd z))) (snd (fst (snd z)))
      (pair (fst k) (snd k)) (snd (snd (snd z))))) :=
  (Copy.restore z).eqTrans (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (allPairs _).symmEq (.refl _))))

def inductionStep : Step test := by
  intro n Γ H z d i ih
  have e := mapTwo .pairCode (Proof.refl (Δ := Γ) H) (restore z)
  have previous := (mapTwo (Inputs.check (guarded test)) (.refl _) e.symmEq).eqTrans ih
  exact (mapTwo test (.refl _) e).eqTrans (prove previous (Copy.unpack _))

def rebuild (old : Proof Δ (invariantAt N p s log key t h v m y f g x c))
    (ok : Proof Δ (authorized N p s key t)) (good : Proof Δ (sourceOk labels s c)) :
    Proof Δ (Seal.Tree.ok (fst labels) (fst (snd labels)) (snd (snd labels)) (Mixed.boardFor s t) (rebuildAt t v f x c h m y g)) := by
  let r := pack t v f x c h m y g
  have law := extract (initial (Δ := Δ) inductionStep c (context N p s log (pair key labels) r))
    (atRoot branch r)
  exact .impElim (.impElim (.impElim (.impElim law (root c)) ok) old) good

def receive (data : Proof Δ (valid N p s log y g x c))
    (call : Proof Δ (Track.caller N p s log f q t r v m g y (Env.obj y)))
    (board : Proof Δ (Depth.Color.Checked.state s))
    (dst : Proof Δ (Depth.Color.coherent (Mixed.boardFor s t)))
    (good : Proof Δ (sourceOk labels s c)) :
    Proof Δ (Seal.Tree.ok (fst labels) (fst (snd labels)) (snd (snd labels)) (Mixed.boardFor s t)
      (rebuildAt t v f x c (Env.obj v) m y g)) := by
  have same := Proof.conjLeft (Proof.conjRight call)
  have num := Proof.conjLeft (Proof.conjRight (Proof.conjRight call))
  have rank := Proof.conjRight same
  have value := Proof.conjLeft (Proof.conjLeft call)
  exact rebuild (key := f) (.conjIntro (beginWalk data call)
    (.conjIntro (replaceBound (.refl _) rank (withinSelf _))
      (.conjIntro (.conjIntro (Proof.conjLeft same).symmEq rank.symmEq) num.symmEq)))
    (.conjIntro (.conjRight value) (.conjIntro board dst)) good
end SealCopy
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
