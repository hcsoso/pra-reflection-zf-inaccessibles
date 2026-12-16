import TimeTravelZF.LinkVaultShadowTracked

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
namespace Frozen
open Correspondence
local notation "numeric" => Library.Partial.Walk.code
namespace Shadow
variable {q e : Term n}
open Source.Quote Library.Encode
variable {A B : F} {Γ : Ctx}
variable {zs shelf : Term n} {driver : Program 4}
def Tracked.clash (old : Tracked Δ driver p i g s (clashAddr f ctx) ctx pc w xs a book log refs kids vault zs shelf)
    (en : Proof Δ (enabled clashRule Replace.scanner (clashAddr f ctx) ctx))
    (src : Proof Δ (.eq f (val (form A))))
    (dst : Proof Δ (.eq (sourceF (pick ctx refs (neg f))) (val (form B)))) :
    let t := pick ctx a (neg f)
    let r := pick ctx refs (neg f)
    let y := keyDot t
    let z := markDot t
    let j := origin t
    Tracked Δ driver p (.unary .succ i) (push (Travel.move y z y z j) g)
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
  have numericCert := lookup old.current.labels (Proof.conjRight hits)
  let t := pick ctx a (neg f)
  have movedLabel := Route.transport (keyData t) (Annotation.page t) (origin t) physicalCert same numericCert
  exact ⟨⟨base.clash en src dst,add (Storage.fetch old.history hit) (change labels movedLabel)⟩,
    old.history⟩
end Shadow
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
