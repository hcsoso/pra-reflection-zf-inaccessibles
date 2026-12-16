import TimeTravelZF.LinkVaultSpecialMixedHistory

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
def frameFor (t : Term n) := dest (Annotation.left t) (counter t) (Annotation.frame t)
def boardFor (s t : Term n) :=
  result s (keyData t) (markData t) (Annotation.page t) (Annotation.pivot t) (origin t) (markDot t)

structure Restored (Δ : List (Formula n)) (gate : Program 1) (N p s log vault shelf t r : Term n) where
  site : Proof Δ (destination gate t r)
  rows : Proof Δ (Archive.env N p (boardFor s t) (context r) (Annotation.deps t) (notes r))
  links : Proof Δ (availableNow log (context r) (notes r) (children r))
  numeric : Proof Δ (Frozen.live (frameFor t) (context r) (notes r) (children r))
  physical : Proof Δ (Cert.covers (world N p (boardFor s t)) (scope log) (context r)
    (Annotation.deps t) (Env.get vault (Links.number r)))
  labels : Proof Δ (Frozen.Shadow.covers (frameFor t) (context r)
    (Env.get vault (Links.number r)) (Env.get shelf (Links.number r)))

def Saved.load (old : Saved Δ gate N p s book log vault shelf)
    (hit : Proof Δ (pointsTo log (size log) f t r)) :
    Restored Δ gate N p s log vault shelf t r := by
  have info := History.fetch old.linked hit
  have vals := Frozen.fetch old.numerical hit
  have eq := numbers (Δ := Δ) (Annotation.left t) (counter t) (Annotation.frame t)
  have same := eq.eqTrans (Frozen.branchNumbers (counter t) (Annotation.frame t)).symmEq
  exact ⟨fetch old.checked hit,Archive.recover _ _ _ _ _ (Ledger.get old.rows (.conjLeft info)),
    .conjRight info,.conjIntro (Frozen.moveSound eq (.conjLeft vals)) (Frozen.moveRows eq (.conjRight vals)),
    Vault.fetch old.physical hit,Frozen.Shadow.reframe same (Frozen.Shadow.Storage.fetch old.labels hit)⟩

def Restored.route (old : Restored Δ gate N p s log vault shelf t r)
    (lookup : Proof Δ (.imp (nonzeroTerm (Annotation.left t))
      (Travel.slot (tableAt p) (counter t) (Annotation.left t)))) :
    Proof Δ (routes (tableAt p) (Annotation.left t) (counter t) (Annotation.frame t)) :=
  .conjIntro (.impIntro (.conjLeft (.impElim (PRA.under _ (.conjLeft old.site)) assumeEq))) lookup
end Mixed
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
