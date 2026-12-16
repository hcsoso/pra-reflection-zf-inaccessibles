import TimeTravelZF.LinkVaultSpecialMixedFresh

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
open Birth
def note (N s x w : Term n) :=
  let q := originAt N s x
  let m := count q
  Annotation.encode m (.unary .succ m) m (fresh N q) (mark N q) (snd (roof N q))
    (fresh N q) .zero .zero w .zero

def pointer (log f : Term n) := Links.ref (size log) f .zero .zero .zero

def entryAt (N s x log f w : Term n) :=
  let q := originAt N s x
  item (size log) f (count q) (fresh N q) .zero .zero w (snd (roof N q)) .zero .zero .zero .zero

def ledgerAt (N s x book : Term n) :=
  snoc book (Ledger.entry (snd (roof N (originAt N s x))) .zero .zero .zero)

def after (N s x log f w : Term n) := snoc log (entryAt N s x log f w)

def raw (s w : Term n) := Term.binary TriggerRecord.saveDenial (count s) w

def issued (p w : Term n) (grade : Proof Δ (Internal.lower N (Funding.required f))) (s x : Term n) :
    Proof Δ (ticket N p (post N s x .zero) f (raw s w) (note N s x w)) :=
  changePayload (Special.physical _ _ _ _)
    (specialTicket p .zero w (countNext N (originAt N s x) .zero) (Special.issue s x grade))

def located (N s x log f w : Term n) :
    let next := after N s x log f w
    Proof Δ (pointsTo next (size next) f (note N s x w) (pointer log f)) :=
  freshHit _ _ _ _ _ _ _ _ _ _ _

def Saved.record (old : Saved Δ gate N p s book log vault shelf)
    (ok : Proof Δ (guarded gate w (entryAt N s x log f w))) :
    Saved Δ gate N p (post N s x .zero) (ledgerAt N s x book)
      (after N s x log f w) (snoc vault .zero) (snoc shelf .zero) :=
  (old.draw x (.numeral 2)).trigger ok

def laterHit (b : Term n) (hit : Proof Δ (pointsTo log (size log) f t r)) :
    Proof Δ (pointsTo (snoc log b) (size (snoc log b)) f t r) :=
  .conjIntro (replaceBound (Birth.length log b).symmEq (.refl _) (withinNext (.conjLeft hit)))
    (.conjIntro (Birth.keep b (.conjLeft (.conjRight hit))) (.conjRight (.conjRight hit)))

def laterTicket (x k : Term n) (ok : Proof Δ (ticket N p s f y t)) :
    Proof Δ (ticket N p (output N s x (.unary .succ k)) f y t) :=
  .conjIntro (.conjLeft ok) (.conjIntro (.conjLeft (.conjRight ok))
    (.conjIntro (.conjLeft (.conjRight (.conjRight ok)))
      (Special.preserve x k (.conjRight (.conjRight (.conjRight ok))))))
end Mixed
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
