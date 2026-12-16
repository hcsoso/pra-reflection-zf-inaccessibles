import TimeTravelZF.LinkVaultSpecialSync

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
def clash (old : Synced Δ driver p i g s (Reindex.child (clashAddr f ctx) pc w xs))
    (sel : Proof Δ (selected ctx xs (neg f) (Travel.denial y t (dest l key frame) deps)))
    (pos : Proof Δ (selected ctx xs f arg))
    (ret : Proof Δ (Denials.live ((source driver).budget p) s y t j a d u v f))
    (ok : Proof Δ (routes (tableAt p) l key frame)) :
    Synced Δ driver p (.unary .succ i) (push (Travel.move y t y t j) g)
      (result s a d u v j t) (active l (.unary .succ key) (dest l key frame)
        (shifted arg j deps)) :=
  resume ok (old.forward (Reindex.resumeClash old.state sel pos (Denials.useLive ret)))

def split (old : Synced Δ driver p i g s (Reindex.child (TreeScan.terminal f h ctx) pc w xs))
    (sel : Proof Δ (selected ctx xs (neg (joinF f h)) (Travel.denial y t (dest l key frame) deps)))
    (ret : Proof Δ (Denials.live ((source driver).budget p) s y t j a d u v (joinF f h)))
    (ok : Proof Δ (routes (tableAt p) l key frame)) :
    Synced Δ driver p (.unary .succ i) (push (Travel.move y t y t j) g)
      (result s a d u v j t) (active l (.unary .succ key) (dest l key frame)
        (shifted (pairArg ctx xs f h) j deps)) :=
  resume ok (old.forward (resumeSplit old.state sel (Denials.useLive ret)))

def instanceAt (old : Synced Δ driver p i g s (Reindex.child (unaryCell 7 (pair f b) ctx r) pc w xs))
    (sel : Proof Δ (selected ctx xs (neg (tagTerm 10 f)) (Travel.denial y t (dest l key frame) deps)))
    (ret : Proof Δ (Denials.live ((source driver).budget p) s y t j a d u v (tagTerm 10 f)))
    (ok : Proof Δ (routes (tableAt p) l key frame)) :
    Synced Δ driver p (.unary .succ i) (push (Travel.move y t y t j) g)
      (result s a d u v j t) (active l (.unary .succ key) (dest l key frame)
        (shifted (instArg w b ctx xs r) j deps)) :=
  resume ok (old.forward (resumeInstance old.state sel (Denials.useLive ret)))

def instanceN (old : Synced Δ driver p i g s (Reindex.child (unaryCell 9 (pair f b) ctx r) pc w xs))
    (sel : Proof Δ (selected ctx xs (neg (tagTerm 11 f)) (Travel.denial y t (dest l key frame) deps)))
    (ret : Proof Δ (Denials.live ((source driver).budget p) s y t j a d u v (tagTerm 11 f)))
    (ok : Proof Δ (routes (tableAt p) l key frame)) :
    Synced Δ driver p (.unary .succ i) (push (Travel.move y t y t j) g)
      (result s a d u v j t) (active l (.unary .succ key) (dest l key frame)
        (shifted (numArg w b ctx xs r) j deps)) :=
  resume ok (old.forward (resumeNum old.state sel (Denials.useLive ret)))
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
