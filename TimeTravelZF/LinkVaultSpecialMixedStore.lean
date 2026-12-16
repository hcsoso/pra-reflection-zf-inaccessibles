import TimeTravelZF.LinkVaultSpecialMixedRead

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
def saveNumerical (k f j v pc l u xs : Term n)
    (ok : Proof Δ (Frozen.live w ctx a refs)) :
    Proof Δ (Entries.valid Frozen.inspect .zero (item k f j v pc l w u ctx xs a refs)) := by
  rw [← Frozen.subst] at ok
  exact (Frozen.equation _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
    ((Test.correct _ Frozen.quantifierFree).give ok)

def saveLabels (f j v pc l u xs a refs : Term n)
    (old : Proof Δ (Frozen.Shadow.Storage.valid log vault shelf))
    (ok : Proof Δ (Frozen.Shadow.covers w ctx kids zs)) :
    Proof Δ (Frozen.Shadow.Storage.valid
      (snoc log (item (size log) f j v pc l w u ctx xs a refs))
      (snoc vault kids) (snoc shelf zs)) := by
  have len := Proof.conjLeft old
  have len' := Proof.conjLeft (Proof.conjRight old)
  have p := (mapTwo Lists.lookup (.refl (snoc vault kids)) len).eqTrans (Birth.last vault kids)
  have q := (mapTwo Lists.lookup (.refl (snoc shelf zs)) len').eqTrans (Birth.last shelf zs)
  have e := Frozen.Shadow.Storage.siteEq (Δ := Δ) j v pc l w
  have here := Frozen.Shadow.reframe (mapOne .rightCode (mapOne bindings e)) ok
  exact .conjIntro ((Birth.length _ _).eqTrans ((mapOne .succ len).eqTrans (Birth.length _ _).symmEq))
    (.conjIntro ((Birth.length _ _).eqTrans ((mapOne .succ len').eqTrans (Birth.length _ _).symmEq))
      (Entries.append (Entries.move (.conjRight (.conjRight old))
        (fun h => Frozen.Shadow.Storage.preserve kids zs h))
        (Frozen.Shadow.Storage.encode _ _ _ _ _ (Frozen.Shadow.Storage.assign p q here))))

def savePhysical (f j v pc l w a refs : Term n)
    (old : Proof Δ (Vault.valid N p s log vault))
    (ok : Proof Δ (Cert.covers (world N p (view s u)) (scope log) ctx xs kids)) :
    Proof Δ (Vault.valid N p s
      (snoc log (item (size log) f j v pc l w u ctx xs a refs)) (snoc vault kids)) := by
  let y := item (size log) f j v pc l w u ctx xs a refs
  have len := Proof.conjLeft old
  have slot := (mapTwo Lists.lookup (.refl (snoc vault kids)) len).eqTrans (Birth.last vault kids)
  exact .conjIntro ((Birth.length _ _).eqTrans ((mapOne .succ len).eqTrans (Birth.length _ _).symmEq))
    (Entries.append (Entries.move (.conjRight old) (fun h => Vault.preserve y kids h))
      (Vault.encode _ _ _ _ (Vault.assign slot (growList y ok))))
end Mixed
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
