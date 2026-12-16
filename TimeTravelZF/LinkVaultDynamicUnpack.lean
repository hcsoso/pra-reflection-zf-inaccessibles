import TimeTravelZF.LinkVaultDynamicClash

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
def split (shape : Proof Δ (Cert.matchesAt (tagTerm 9 d) x c))
    (ok : Proof Δ (Shadow.valid (numeric w (tagTerm 9 d)) c z)) :
    Proof Δ (.conj (Shadow.valid (numeric w (fst d)) (lhs c) (lhs z))
      (Shadow.valid (numeric w (snd d)) (rhs c) (rhs z))) := by
  have eq := Frozen.codeEq (Δ := Δ) (w := w) (v := w) (.refl _)
    (mapTwo .nodeCode (.refl (.numeral 9)) (PairRange.allPairs d).symmEq)
  exact Shadow.parts shape (Shadow.change (eq.eqTrans (conjunction true _ _ _)) ok)

def unpackRows (hit : Proof Δ (mem ctx (tagTerm 9 d))) (live : Proof Δ (Frozen.live w ctx a refs))
    (certs : Proof Δ (Cert.covers s g ctx xs kids)) (labels : Proof Δ (Shadow.covers w ctx kids zs)) :
    let c := pick ctx kids (tagTerm 9 d)
    let h := push (fst d) (push (snd d) ctx)
    Proof Δ (.conj (Frozen.live w h (annotations c a) (pointers c refs))
      (Shadow.covers w h (trees c kids) (trees (pick ctx zs (tagTerm 9 d)) zs))) := by
  have cert := Cert.lookup certs hit
  have parts := Proof.conjRight (Cert.split cert)
  have both := split (Proof.conjLeft cert) (Shadow.lookup labels hit)
  have tail := Dynamic.insert live (Proof.conjLeft (Proof.conjRight parts)) (Proof.conjRight both)
  have full := Dynamic.insert tail (Proof.conjLeft (Proof.conjLeft parts)) (Proof.conjLeft both)
  exact .conjIntro full (Shadow.add (Shadow.add labels (.conjRight both)) (.conjLeft both))

def quotedUnpack (old : Shadow.Tracked Δ driver p i g s (unaryCell 3 d ctx l) ctx pc w xs a book log refs kids vault zs shelf)
    (hit : Proof Δ (mem ctx (tagTerm 9 d)))
    (child : Proof Δ (provesAt Library.rule l (push (fst d) (push (snd d) ctx)))) :
    let c := pick ctx kids (tagTerm 9 d)
    Shadow.Tracked Δ driver p (.unary .succ i) (moveList g s) (board ((source driver).budget p) g s)
      l (push (fst d) (push (snd d) ctx)) pc w (projected ctx xs d)
      (annotations c a) book log (pointers c refs) (trees c kids) vault (trees (pick ctx zs (tagTerm 9 d)) zs) shelf := by
  have oldRows := old.current.guarded
  have result := unpackRows hit oldRows.ok oldRows.state.live.certs old.current.labels
  exact ⟨⟨⟨oldRows.state.quotedUnpack hit child,.conjLeft result,oldRows.archive⟩,.conjRight result⟩,
    old.history⟩
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
