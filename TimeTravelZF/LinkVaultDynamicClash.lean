import TimeTravelZF.LinkVaultDynamicTransfer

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
def clash (old : Shadow.Tracked Δ driver p i g s (clashAddr f ctx) ctx pc w xs a book log refs kids vault zs shelf)
    (en : Proof Δ (enabled clashRule Replace.scanner (clashAddr f ctx) ctx)) :
    let t := pick ctx a (neg f)
    let r := pick ctx refs (neg f)
    let y := keyDot t
    let z := markDot t
    let j := origin t
    Shadow.Tracked Δ driver p (.unary .succ i) (push (Travel.move y z y z j) g)
      (result s (keyData t) (markData t) (Annotation.page t) (Annotation.pivot t) j z)
      (Annotation.left t) (push (sourceF r) (context r)) (.unary .succ (counter t))
      (Exit.branch (counter t) (Annotation.frame t)) (shifted (pick ctx xs f) j (Annotation.deps t))
      (push (moved (keyData t) (Annotation.page t) (pick ctx a f)) (notes r)) book log
      (push (pick ctx refs f) (children r))
      (push (Transport.tree (keyData t) (Annotation.page t) j (pick ctx kids f) (sourceF r)) (Env.get vault (Links.number r))) vault
      (push (pick ctx zs f) (Env.get shelf (Links.number r))) shelf := by
  have hits := both en
  have base := old.current.guarded
  have back := Frozen.access base.ok base.archive base.state.live.state.run.active (Proof.conjLeft hits)
  have hit := Proof.conjLeft back
  have same := Proof.conjRight (Proof.conjRight hit)
  have labels := Proof.conjRight (Proof.conjRight back)
  have physicalCert := Cert.lookup base.state.live.certs (Proof.conjRight hits)
  have numericCert := Shadow.lookup old.current.labels (Proof.conjRight hits)
  let t := pick ctx a (neg f)
  have movedLabel := Route.transport (keyData t) (Annotation.page t) (origin t) physicalCert same numericCert
  exact ⟨⟨⟨base.state.clash en,Dynamic.resume _ _ base.ok (.conjLeft (.conjRight back)) (.conjRight hits)
    same labels,base.archive⟩,Shadow.add (Storage.fetch old.history hit) (Shadow.change labels movedLabel)⟩,
    old.history⟩

def cutLabel (N s g f ctx pc w xs l a refs log : Term n) :
    Proof Δ (Shadow.valid (numeric w (neg f)) (cutTree N s g f ctx pc w xs l a refs log)
      (Shadow.cutLabel w f)) := by
  have fresh := Frozen.take (Frozen.issue (Δ := Δ) N s g f ctx pc w xs l a refs log)
  have link := (Frozen.codeEq (w := w) (v := w) (.refl _) (tailEq (.numeral 8) f).symmEq).eqTrans
    (Proof.impElim fresh (headEq _ _))
  exact Shadow.change (negative true f (Env.nums w)).symmEq (Shadow.deny _ _ _ _ _ link)

def right (old : Shadow.Tracked Δ driver p i g s (cutCell f ctx l r) ctx pc w xs a book log refs kids vault zs shelf)
    (en : Proof Δ (enabled cutRule Replace.scanner (cutCell f ctx l r) ctx)) :
    let N := (source driver).budget p
    Shadow.Tracked Δ driver p (.unary .succ i) (Exit.moves s g) (Exit.dst N s g) r (push (neg f) ctx)
      (.binary skipLeft pc l) w (Exit.saved N s g (Exit.branch pc w) xs)
      (push (token N s g pc w xs l) a) (Ledger.insert N s g ctx xs a book)
      (Links.add N s g f ctx pc w xs l a refs log) (push (ref (size log) f ctx a refs) refs)
      (push (cutTree N s g f ctx pc w xs l a refs log) kids) (snoc vault kids)
      (push (Shadow.cutLabel w f) zs) (snoc shelf zs) :=
  ⟨⟨old.current.guarded.right en,Shadow.add old.current.labels (cutLabel _ _ _ _ _ _ _ _ _ _ _ _)⟩,
    Storage.store _ _ _ _ _ _ _ _ _ old.history old.current.labels⟩

def quotedCut (old : Shadow.Tracked Δ driver p i g s (cutCell f ctx l r) ctx pc w xs a book log refs kids vault zs shelf)
    (left : Proof Δ (provesAt Library.rule l (push f ctx)))
    (right : Proof Δ (provesAt Library.rule r (deniedCtx f ctx))) :
    let N := (source driver).budget p
    Shadow.Tracked Δ driver p (.unary .succ i) (Exit.moves s g) (Exit.dst N s g) r (push (neg f) ctx)
      (.binary skipLeft pc l) w (Exit.saved N s g (Exit.branch pc w) xs)
      (push (token N s g pc w xs l) a) (Ledger.insert N s g ctx xs a book)
      (Links.add N s g f ctx pc w xs l a refs log) (push (ref (size log) f ctx a refs) refs)
      (push (cutTree N s g f ctx pc w xs l a refs log) kids) (snoc vault kids)
      (push (Shadow.cutLabel w f) zs) (snoc shelf zs) :=
  ⟨⟨old.current.guarded.quotedCut left right,Shadow.add old.current.labels (cutLabel _ _ _ _ _ _ _ _ _ _ _ _)⟩,
    Storage.store _ _ _ _ _ _ _ _ _ old.history old.current.labels⟩
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
