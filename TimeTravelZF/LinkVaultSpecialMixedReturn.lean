import TimeTravelZF.LinkVaultSpecialMixedMove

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
def Restored.authorize (old : Restored Δ gate N p s log vault shelf t r)
    (ok : Proof Δ (ticket N p s f x t)) :
    Proof Δ (routes (tableAt p) (Annotation.left t) (counter t) (Annotation.frame t)) := by
  have rule := Proof.conjLeft (Proof.conjRight (Proof.conjRight ok))
  exact old.route (.impIntro (.conjLeft (.conjRight
    (.impElim (PRA.under _ rule) (branchAssumption _)))))

def selectedPayload (sel : Proof Δ (selected ctx xs (neg f) x))
    (ok : Proof Δ (ticket N p s f x t)) :
    Proof Δ (selected ctx xs (neg f) (payload t)) :=
  sel.eqTrans (mapOne .succ (.conjLeft ok))

def traceFor (g t : Term n) :=
  push (Travel.move (keyDot t) (markDot t) (keyDot t) (markDot t) (origin t)) g

def nextFor (t arg : Term n) :=
  active (Annotation.left t) (.unary .succ (counter t)) (frameFor t)
    (shifted arg (origin t) (Annotation.deps t))

variable {driver : Program 4}

def Saved.resumeClash (archive : Saved Δ gate ((source driver).budget p) p s book log vault shelf)
    (old : Synced Δ driver p i g s (Reindex.child (clashAddr f ctx) pc w xs))
    (sel : Proof Δ (selected ctx xs (neg f) x))
    (pos : Proof Δ (selected ctx xs f arg))
    (ok : Proof Δ (ticket ((source driver).budget p) p s f x t))
    (hit : Proof Δ (pointsTo log (size log) f t r)) :
    Synced Δ driver p (.unary .succ i) (traceFor g t) (boardFor s t) (nextFor t arg) :=
  Special.clash old (selectedPayload sel ok) pos (.conjRight (.conjRight (.conjRight ok)))
    ((archive.load hit).authorize ok)

def Saved.resumeSplit (archive : Saved Δ gate ((source driver).budget p) p s book log vault shelf)
    (old : Synced Δ driver p i g s (Reindex.child (TreeScan.terminal f h ctx) pc w xs))
    (sel : Proof Δ (selected ctx xs (neg (joinF f h)) x))
    (ok : Proof Δ (ticket ((source driver).budget p) p s (joinF f h) x t))
    (hit : Proof Δ (pointsTo log (size log) (joinF f h) t r)) :
    Synced Δ driver p (.unary .succ i) (traceFor g t) (boardFor s t) (nextFor t (pairArg ctx xs f h)) :=
  Special.split old (selectedPayload sel ok) (.conjRight (.conjRight (.conjRight ok)))
    ((archive.load hit).authorize ok)

def Saved.resumeInstanceAt (archive : Saved Δ gate ((source driver).budget p) p s book log vault shelf)
    (old : Synced Δ driver p i g s (Reindex.child (unaryCell 7 (pair f b) ctx k) pc w xs))
    (sel : Proof Δ (selected ctx xs (neg (tagTerm 10 f)) x))
    (ok : Proof Δ (ticket ((source driver).budget p) p s (tagTerm 10 f) x t))
    (hit : Proof Δ (pointsTo log (size log) (tagTerm 10 f) t r)) :
    Synced Δ driver p (.unary .succ i) (traceFor g t) (boardFor s t) (nextFor t (instArg w b ctx xs k)) :=
  Special.instanceAt old (selectedPayload sel ok) (.conjRight (.conjRight (.conjRight ok)))
    ((archive.load hit).authorize ok)

def Saved.resumeInstanceN (archive : Saved Δ gate ((source driver).budget p) p s book log vault shelf)
    (old : Synced Δ driver p i g s (Reindex.child (unaryCell 9 (pair f b) ctx k) pc w xs))
    (sel : Proof Δ (selected ctx xs (neg (tagTerm 11 f)) x))
    (ok : Proof Δ (ticket ((source driver).budget p) p s (tagTerm 11 f) x t))
    (hit : Proof Δ (pointsTo log (size log) (tagTerm 11 f) t r)) :
    Synced Δ driver p (.unary .succ i) (traceFor g t) (boardFor s t) (nextFor t (numArg w b ctx xs k)) :=
  Special.instanceN old (selectedPayload sel ok) (.conjRight (.conjRight (.conjRight ok)))
    ((archive.load hit).authorize ok)
end Mixed
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
