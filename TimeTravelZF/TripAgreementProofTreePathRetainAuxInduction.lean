import TimeTravelZF.TripAgreementProofTreePathRetainAuxDispatch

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

open RebuildRows
variable {key H out : Term n} {rev : Bool} {op : Program 2}

namespace AuxCheck
variable {D : Check}

def prove (P : Check.Preserved D)
    (ih : Proof Δ (below (test D rev op) H (context N p s log key r) (addr H d i)))
    (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))) :
    Proof Δ (query (test D rev op) H (context N p s log key r) d i) := by
  let A := allowed H d i c
  let B := direction rev op t h v f y g
  let C := valid N p s log y g x c
  let E := D.ok key s c
  have F : Frame D rev op (C :: B :: A :: Δ) H r d i N p s log key t v f x c h m y g :=
    ⟨P,PRA.under C (PRA.under B (PRA.under A ih)),PRA.under C (PRA.under B (PRA.under A e)),
      .logical (.premise (.succ (.succ .zero)))⟩
  exact submit e (.impIntro (.impIntro (.impIntro (.impIntro (dispatch (F.under E)
    (.conjIntro (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero))))
    (.logical (.premise .zero)))))))

def inductionStep (P : Check.Preserved D) (rev : Bool) (op : Program 2) : Step (test D rev op) := by
  intro n Γ H z d i ih
  have e := mapTwo .pairCode (Proof.refl (Δ := Γ) H) (Copy.restore z)
  have previous := (mapTwo (Inputs.check (guarded (test D rev op))) (.refl _) e.symmEq).eqTrans ih
  exact (mapTwo (test D rev op) (.refl _) e).eqTrans (prove P previous (Copy.unpack _))

def preserve (P : Check.Preserved D) (dir : Proof Δ (direction rev op t h v f y g))
    (old : Proof Δ (valid N p s log y g x c)) (chk : Proof Δ (D.ok key s c)) :
    Proof Δ (D.ok key s (rebuild t v f x c h y g)) := by
  let r := pack t v f x c h .zero y g
  have law := extract (initial (Δ := Δ) (inductionStep P rev op) c (context N p s log key r))
    (atRoot branch r)
  exact .impElim (.impElim (.impElim (.impElim law (root c)) dir) old) chk

def inspection (dir : Proof Δ (direction rev op t h v f y g))
    (old : Proof Δ (valid N p s log y g x c)) (chk : Proof Δ (Depth.Inspect.ok s c)) :
    Proof Δ (Depth.Inspect.ok s (rebuild t v f x c h y g)) :=
  preserve (key := .zero) Check.inspectProof dir old chk

def deep (dir : Proof Δ (direction rev op t h v f y g))
    (old : Proof Δ (valid N p s log y g x c)) (chk : Proof Δ (Depth.Deep.ok c)) :
    Proof Δ (Depth.Deep.ok (rebuild t v f x c h y g)) :=
  preserve (key := .zero) Check.deepProof dir old chk

end AuxCheck

end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
