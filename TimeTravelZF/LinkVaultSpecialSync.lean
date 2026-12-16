import TimeTravelZF.LinkVaultSpecialReturn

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
variable {driver : Program 4}

def recode (eq : Proof Δ (.eq x h)) (old : Synced Δ driver p i g s x) :
    Synced Δ driver p i g s h :=
  ⟨.conjIntro ((Proof.conjLeft old.state).eqTrans
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) eq))) (.conjRight old.state),
    old.tape,old.legal⟩

def resume (ok : Proof Δ (routes (tableAt p) l key frame))
    (old : Synced Δ driver p i g s (Exit.next (tableAt p) (dest l key frame) deps arg j)) :
    Synced Δ driver p i g s (active l (.unary .succ key) (dest l key frame) (shifted arg j deps)) :=
  recode (returned deps arg j ok) old

def toSpecial (ok : Proof Δ (nonzeroTerm (fst frame)))
    (old : Synced Δ driver p i g s (Exit.next (tableAt p) frame deps arg j)) :
    Synced Δ driver p i g s (pair .zero (pair frame (shifted arg j deps))) :=
  recode (mapTwo .pairCode (Exit.special _ ok) (.refl _)) old

def toProof (ok : Proof Δ (Travel.slot (tableAt p) key l))
    (old : Synced Δ driver p i g s (Exit.next (tableAt p) (Exit.branch key frame) deps arg j)) :
    Synced Δ driver p i g s (Reindex.child l (.unary .succ key) (Exit.branch key frame)
      (shifted arg j deps)) :=
  recode (mapTwo .pairCode (Exit.branchTarget frame ok) (.refl _)) old

/-- Sending relocates the marked dots. The saved frame and dependencies
are the original ones, including the nonzero entry kind. -/
def send (j y t frame deps : Term n) :
    Proof Δ (.eq (sent j (Travel.denial y t frame deps))
      (Travel.denial (plus (.unary .succ j) y) (plus (.unary .succ j) t) frame deps)) :=
  Env.sendFrozen 1 _ _ _ _

def sendSaved (j m w v kind k : Term n) :
    let y := plus m (.numeral 2)
    let frame := Env.saved w v (pair kind k)
    Proof Δ (.eq (sent j (.binary TriggerRecord.saveDenial m frame))
      (Travel.denial (plus (.unary .succ j) y) (plus (.unary .succ j) (plus y .one)) frame .zero)) :=
  (mapTwo sendCode (denialEq _ _) (.refl _)).eqTrans (send _ _ _ _ _)
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
