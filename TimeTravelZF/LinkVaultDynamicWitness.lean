import TimeTravelZF.LinkVaultDynamicRows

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
def openBody (shape : Proof Δ (Cert.matchesAt (tagTerm 10 d) x c))
    (ok : Proof Δ (Shadow.valid (numeric w (tagTerm 10 d)) c z)) :
    Proof Δ (Shadow.valid (numeric (Env.extended false w (lhs x)) d) (lhs c) (lhs z)) := by
  have label := Shadow.change (object true d (Env.nums w)) ok
  have same := Frozen.codeEq (Δ := Δ) (w := Env.extended false w (lhs x)) (v := w)
    (Proof.conjRight (Env.extendEq false w (lhs x))) (.refl d)
  exact Shadow.change same.symmEq (Shadow.object shape label)

def witness (old : Shadow.Tracked Δ driver p i g s x ctx pc w xs a book log refs kids vault zs shelf)
    (en : Proof Δ (enabled witnessRule Replace.scanner x ctx)) :
    let d := argument x
    let y := witnessValue ctx xs d
    let c := lhs (pick ctx kids (tagTerm 10 d))
    let z := lhs (pick ctx zs (tagTerm 10 d))
    Shadow.Tracked Δ driver p (.unary .succ i) (moveList g s) (board ((source driver).budget p) g s)
      (lhs x) (push d (imageOf Commute.targetLift ctx)) pc (Env.extended false w (lhs y))
      (push (rhs y) xs) (push (note c) a) book log (push (pointer c) refs)
      (push c (imageOf Retype.liftCode kids)) vault (push z zs) shelf := by
  have base := old.current.guarded
  have pos := memberBridge (Proof.conjLeft (Proof.conjRight (witnessFacts en)))
  have cert := Cert.lookup base.state.live.certs pos
  have data := Transport.openBody cert (headEq _ _)
  have head := Cert.relabel (tailEq _ _) (.refl _) (Proof.conjRight data)
  have label := openBody (Proof.conjLeft cert) (Shadow.lookup old.current.labels pos)
  let y := witnessValue ctx xs (argument x)
  have tail := liftLive (lhs y) base.ok
  have rest := liftLabels (lhs y) base.state.live.certs old.current.labels
  exact ⟨⟨⟨base.state.openWitness en, insert tail (Proof.conjLeft head) label, base.archive⟩,
    Shadow.add rest label⟩,old.history⟩
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
