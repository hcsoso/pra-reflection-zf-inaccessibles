import TimeTravelZF.TripAgreementProofTreePathCopyDispatch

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
namespace Copy
open Cert (sent)
open Cert.Vault.Special
open Annotation (origin)
variable {key H out : Term n}

def prove (ih : Proof Δ (below test H (context N p s log key r) (addr H d i)))
    (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))) :
    Proof Δ (query test H (context N p s log key r) d i) := by
  let A := allowed H d i c
  let B := authorized N p s key t
  let C := invariantAt N p s log key t h v m y f g x c
  have F : Frame (C :: B :: A :: Δ) H r d i N p s log key t v f x c h m y g :=
    ⟨PRA.under C (PRA.under B (PRA.under A ih)),PRA.under C (PRA.under B (PRA.under A e)),
      .logical (.premise (.succ (.succ .zero))),.logical (.premise (.succ .zero))⟩
  exact submit e (.impIntro (.impIntro (.impIntro (dispatch F (.logical (.premise .zero))))))

def unpack (q : Term n) :
    Proof Δ (.eq q (pack (note q) (target q) (label q) (payload q) (cert q)
      (fst (fst (extra q))) (snd (fst (extra q))) (fst (snd (extra q))) (snd (snd (extra q))))) := by
  have aux := (mapTwo .pairCode (allPairs (Δ := Δ) (fst (extra q))) (allPairs (snd (extra q)))).eqTrans
    (allPairs (extra q))
  have c := (mapTwo .pairCode (.refl (cert q)) aux).eqTrans (allPairs (snd (snd q)))
  have b := (mapTwo .pairCode (allPairs (fst (snd q))) c).eqTrans (allPairs (snd q))
  exact ((mapTwo .pairCode (allPairs (fst q)) b).eqTrans (allPairs q)).symmEq

def restore (z : Term n) :
    Proof Δ (.eq z (context (fst (fst z)) (snd (fst z)) (fst (fst (snd z))) (snd (fst (snd z)))
      (fst (snd (snd z))) (snd (snd (snd z))))) :=
  ((mapTwo .pairCode (allPairs (fst z))
    ((mapTwo .pairCode (allPairs (fst (snd z))) (allPairs (snd (snd z)))).eqTrans
      (allPairs (snd z)))).eqTrans (allPairs z)).symmEq

def inductionStep : Step test := by
  intro n Γ H z d i ih
  have e := mapTwo .pairCode (Proof.refl (Δ := Γ) H) (restore z)
  have previous := (mapTwo (Inputs.check (guarded test)) (.refl _) e.symmEq).eqTrans ih
  exact (mapTwo test (.refl _) e).eqTrans (prove previous (unpack _))

def rebuildAt (t v f x c h m y g : Term n) := run branch assemble c (pack t v f x c h m y g)

def rebuildCertified (old : Proof Δ (invariantAt N p s log key t h v m y f g x c))
    (ok : Proof Δ (authorized N p s key t)) :
    Proof Δ (certified N p s log t v f x c (rebuildAt t v f x c h m y g)) := by
  let r := pack t v f x c h m y g
  have law := extract (initial (Δ := Δ) inductionStep c (context N p s log key r)) (atRoot branch r)
  exact .impElim (.impElim (.impElim law (root c)) ok) old

/-- A saved receiver can consume the actual proof sent on the new board.
The constructed certificate is a term involving only primitive recursive
programs and the data of the call. -/
def receiveCertified (data : Proof Δ (valid N p s log y g x c))
    (call : Proof Δ (Track.caller N p s log f q t r v m g y (Env.obj y))) :
    Proof Δ (certified N p s log t v f x c
      (rebuildAt t v f x c (Env.obj v) m y g)) := by
  have same := Proof.conjLeft (Proof.conjRight call)
  have num := Proof.conjLeft (Proof.conjRight (Proof.conjRight call))
  have rank := Proof.conjRight same
  have value := Proof.conjLeft (Proof.conjLeft call)
  exact rebuildCertified (key := f) (.conjIntro (beginWalk data call)
    (.conjIntro (replaceBound (.refl _) rank (withinSelf _))
      (.conjIntro (.conjIntro (Proof.conjLeft same).symmEq rank.symmEq) num.symmEq)))
    (.conjRight value)

def rebuildValid (old : Proof Δ (invariantAt N p s log key t h v m y f g x c))
    (ok : Proof Δ (authorized N p s key t)) :
    Proof Δ (conclusion N p s log t v f x (rebuildAt t v f x c h m y g)) :=
  .conjLeft (rebuildCertified old ok)

def receive (data : Proof Δ (valid N p s log y g x c))
    (call : Proof Δ (Track.caller N p s log f q t r v m g y (Env.obj y))) :
    Proof Δ (valid N p (Mixed.boardFor s t) log v f (sent (origin t) x)
      (rebuildAt t v f x c (Env.obj v) m y g)) :=
  .conjLeft (receiveCertified data call)
end Copy
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
