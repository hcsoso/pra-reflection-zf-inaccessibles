import TimeTravelZF.LinkVaultDynamicLogic

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Dynamic
open Library.Partial.Walk
variable {src : Bool} {R : Formula n}
open Frozen Frozen.Shadow Correspondence
variable {zs shelf : Term n} {driver : Program 4}
local notation "numeric" => Library.Partial.Walk.code
def deniedLink (same : Proof Δ (compatible f h)) (link : Proof Δ (agreement w v f h)) :
    Proof Δ (.imp (.eq (hd h) (.numeral 8)) (agreement v w (tl h) (tl f))) := by
  let P := Formula.eq (hd h) (.numeral 8)
  have tag := (PRA.under P (Proof.conjLeft (weak same))).eqTrans assumeEq
  have left := peel w tag
  have right := peel (Δ := P :: Δ) (f := h) v assumeEq
  exact .impIntro (Library.Partial.Walk.strip 8 (right.symmEq.eqTrans
    ((PRA.under P link.symmEq).eqTrans left)))

def transfer (same : Proof Δ (compatible f h)) (link : Proof Δ (agreement w v f h))
    (ok : Proof Δ (Library.Eval.holds w f)) : Proof Δ (Library.Eval.holds v h) := by
  let P := Formula.eq (hd h) (.numeral 6)
  have tag := (PRA.under P (Proof.conjLeft (weak same))).eqTrans assumeEq
  have left := equation w tag
  have right := equation (Δ := P :: Δ) (f := h) v assumeEq
  have fields := Library.Partial.Walk.strip 6
    (left.symmEq.eqTrans ((PRA.under P link).eqTrans right))
  have l := Library.Partial.Walk.strip 0 ((pairFields.left _ _).symmEq.eqTrans
    ((mapOne .leftCode fields).eqTrans (pairFields.left _ _)))
  have r := Library.Partial.Walk.strip 0 ((pairFields.right _ _).symmEq.eqTrans
    ((mapOne .rightCode fields).eqTrans (pairFields.right _ _)))
  exact .impIntro (l.symmEq.eqTrans ((Proof.impElim (PRA.under _ ok) tag).eqTrans r))

def resume (b u : Term n) (old : Proof Δ (Frozen.live w ctx a refs))
    (prev : Proof Δ (Frozen.live v g ann kids)) (pos : Proof Δ (mem ctx f))
    (same : Proof Δ (compatible f h)) (link : Proof Δ (agreement w v f h)) :
    Proof Δ (Frozen.live v (push h g) (push (moved b u (pick ctx a f)) ann)
      (push (pick ctx refs f) kids)) :=
  .conjIntro (Library.Eval.addEntry (.conjLeft prev)
    (transfer same link (Library.Eval.atMember (.conjLeft old) pos)))
    (Inputs.extend (.conjRight prev) (Frozen.carry b u same
      (.conjRight (.conjRight (Inputs.select (.conjRight old) pos))) (deniedLink same link)))

def insert (old : Proof Δ (Frozen.live w ctx a refs))
    (shape : Proof Δ (Cert.matchesAt f x c)) (ok : Proof Δ (Shadow.valid (numeric w f) c z)) :
    Proof Δ (Frozen.live w (push f ctx) (push (note c) a) (push (pointer c) refs)) := by
  refine .conjIntro (Library.Eval.addEntry (.conjLeft old) (.impIntro ?_))
    (Inputs.extend (.conjRight old) (Frozen.give (.impIntro ?_)))
  · let P := Formula.eq (hd f) (.numeral 6)
    have e := equation (Δ := P :: Δ) (f := f) w assumeEq
    exact Library.Partial.Walk.strip 0
      (Shadow.equal (PRA.under P shape) (Shadow.change e (PRA.under P ok)))
  · let P := Formula.eq (hd f) (.numeral 8)
    have raw := peel (Δ := P :: Δ) (f := f) w assumeEq
    have tag := (mapOne .leftCode (mapOne .pred raw)).eqTrans (headEq _ _)
    have body := (mapOne .rightCode (mapOne .pred raw)).eqTrans (tailEq _ _)
    exact body.symmEq.eqTrans (Shadow.expose (PRA.under P shape) (PRA.under P ok) tag)
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
