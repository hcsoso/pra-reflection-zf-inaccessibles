import TimeTravelZF.LinkVaultSpecialMixedReturn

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
namespace Special
variable {frame deps kind key : Term n}
namespace Mixed
variable {gate : Program 1} {zs shelf : Term n}
def specialTicket (p pc frame : Term n) (len : Proof Δ (.eq (width u) (.unary .succ j)))
    (live : Proof Δ (Denials.live N s y z j b c u v f)) :
    Proof Δ (ticket N p s f (Travel.denial y z frame .zero)
      (Annotation.encode y z j b c u v pc .zero frame .zero)) := by
  have eq := mapTwo .nodeCode (Proof.refl (Δ := Δ) (.numeral 6))
    (mapTwo .pairCode (.refl y) (mapTwo .pairCode (.refl z)
      (mapTwo .pairCode (destZero pc frame) (.refl .zero))))
  exact changePayload eq.symmEq (construct _ _ (.conjIntro len
    (.conjIntro (.impIntro (.absurd (.impElim (branchAssumption _) (.refl .zero)))) live)))

def freshTarget (log f y z j b c u v pc w : Term n) :
    Proof Δ (.eq (Links.target (Annotation.encode y z j b c u v pc .zero w .zero)
      (Links.ref (size log) f .zero .zero .zero))
      (item (size log) f j v pc .zero w u .zero .zero .zero .zero)) := by
  let r := Links.ref (size log) f .zero .zero .zero
  have e0 := Proof.refl (Δ := Δ) r
  have e1 := Annotation.tail e0
  have e2 := Annotation.tail e1
  have e3 := Annotation.tail e2
  have data := mapTwo .pairCode (.refl u)
    (mapTwo .pairCode (Annotation.head e2) (mapTwo .pairCode (.refl .zero) (Annotation.head e3)))
  exact (Links.encoded _ _ _ _ _ _ _ _ _ _ _ _).eqTrans (mapTwo .pairCode (Annotation.head e0)
    (mapTwo .pairCode (Annotation.head e1)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode data (Annotation.tail e3)))))

def freshHit (log f y z j b c u v pc w : Term n) :
    let next := insert log f j v pc w u .zero .zero .zero .zero
    Proof Δ (pointsTo next (size next) f (Annotation.encode y z j b c u v pc .zero w .zero)
      (Links.ref (size log) f .zero .zero .zero)) := by
  let r := Links.ref (size log) f .zero .zero .zero
  let row := item (size log) f j v pc .zero w u .zero .zero .zero .zero
  have k : Proof Δ (.eq (Links.number r) (size log)) := pairFields.left _ _
  have src : Proof Δ (.eq (sourceF r) f) :=
    (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
  have hit := (mapTwo Lists.lookup (.refl (snoc log row)) k).eqTrans (Birth.last log row)
  have lt := replaceBound (Birth.length log row).symmEq (mapOne .succ k.symmEq)
    (withinSelf (.unary .succ (size log)))
  exact .conjIntro lt (.conjIntro
    (hit.eqTrans (mapOne .succ (freshTarget _ _ _ _ _ _ _ _ _ _ _).symmEq))
    (formulaEq src.symmEq))
end Mixed
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
