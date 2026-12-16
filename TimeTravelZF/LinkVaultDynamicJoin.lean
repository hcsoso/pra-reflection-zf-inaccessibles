import TimeTravelZF.LinkVaultDynamicUnpack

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
def unpack (old : Shadow.Tracked Δ driver p i g s x ctx pc w xs a book log refs kids vault zs shelf)
    (en : Proof Δ (enabled unpackRule Replace.scanner x ctx)) :
    let d := argument x
    let c := pick ctx kids (tagTerm 9 d)
    Shadow.Tracked Δ driver p (.unary .succ i) (moveList g s) (board ((source driver).budget p) g s)
      (lhs x) (push (fst d) (push (snd d) ctx)) pc w (projected ctx xs d)
      (annotations c a) book log (pointers c refs) (trees c kids) vault (trees (pick ctx zs (tagTerm 9 d)) zs) shelf := by
  have hit := memberBridge (Proof.conjLeft (Proof.conjRight (unpackElim en)))
  have base := old.current.guarded
  have out := unpackRows hit base.ok base.state.live.certs old.current.labels
  exact ⟨⟨⟨base.state.unpack en,.conjLeft out,base.archive⟩,.conjRight out⟩,old.history⟩

def pairLabel (w f h u v : Term n) := node (joinF (numeric w f) (numeric w h)) u v

def combine (x y : Term n) (left : Proof Δ (Shadow.valid (numeric w f) a u))
    (right : Proof Δ (Shadow.valid (numeric w h) b v)) :
    Proof Δ (Shadow.valid (numeric w (joinF f h)) (pairTree f h x y a b) (pairLabel w f h u v)) := by
  let L := numeric w f
  let B := numeric w h
  have no (i : Nat) (ne : 9 ≠ i) {R : Formula n} :
      Proof Δ (.imp (.eq (hd (joinF L B)) (.numeral i)) R) :=
    .impIntro (.absurd (.impElim (Anchor.distinct 9 i ne) ((headEq _ _).symmEq.eqTrans assumeEq)))
  have data := tailEq (Δ := Δ) (.numeral 9) (pair L B)
  have l := Shadow.change ((mapOne .leftCode data).eqTrans (pairFields.left _ _)).symmEq left
  have r := Shadow.change ((mapOne .rightCode data).eqTrans (pairFields.right _ _)).symmEq right
  refine Shadow.change (conjunction true f h (Env.nums w)).symmEq ?_
  exact Shadow.make (.conjIntro ((headEq _ _).eqTrans (headEq _ _).symmEq)
    (.conjIntro (.conjIntro (no 6 (by decide)) (no 7 (by decide)))
      (.conjIntro (no 8 (by decide)) (.conjIntro (.impIntro (PRA.under _ (.conjIntro l r)))
        (.conjIntro (no 10 (by decide)) (no 11 (by decide)))))))

def returnPair (old : Shadow.Tracked Δ driver p i g s (TreeScan.terminal f h ctx) ctx pc w xs a book log refs kids vault zs shelf)
    (left : Proof Δ (mem ctx f)) (right : Proof Δ (mem ctx h))
    (negative : Proof Δ (mem ctx (neg (joinF f h)))) :
    let t := pick ctx a (neg (joinF f h))
    let r := pick ctx refs (neg (joinF f h))
    let c := Transport.tree (keyData t) (Annotation.page t) (origin t) (joined ctx xs kids f h) (sourceF r)
    Shadow.Tracked Δ driver p (.unary .succ i) (tripMoves g t) (returnsTo s t)
      (Annotation.left t) (push (sourceF r) (context r)) (.unary .succ (counter t))
      (Exit.branch (counter t) (Annotation.frame t))
      (shifted (pairArg ctx xs f h) (origin t) (Annotation.deps t))
      (push (note c) (notes r)) book log (push (pointer c) (children r))
      (push c (Env.get vault (Links.number r))) vault
      (push (pairLabel w f h (pick ctx zs f) (pick ctx zs h)) (Env.get shelf (Links.number r))) shelf := by
  let t := pick ctx a (neg (joinF f h))
  have base := old.current.guarded
  have back := Frozen.access base.ok base.archive base.state.live.state.run.active negative
  have hit := Proof.conjLeft back
  have same := Proof.conjRight (Proof.conjRight hit)
  have tag := (Proof.conjLeft (weak same)).symmEq.eqTrans (headEq _ _)
  have cert := Cert.combine (Cert.lookup base.state.live.certs left) (Cert.lookup base.state.live.certs right)
  have label := Dynamic.combine (Exit.get ctx xs f) (Exit.get ctx xs h)
    (Shadow.lookup old.current.labels left) (Shadow.lookup old.current.labels right)
  have out := Route.transport (keyData t) (Annotation.page t) (origin t) cert same label
  have head := Shadow.change (Proof.conjRight (Proof.conjRight back)) out
  exact ⟨⟨⟨base.state.split left right negative, Frozen.insert (j := 9) (by decide) (by decide)
    tag (.conjLeft (.conjRight back)) _ _, base.archive⟩,
    Shadow.add (Storage.fetch old.history hit) head⟩,old.history⟩
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
