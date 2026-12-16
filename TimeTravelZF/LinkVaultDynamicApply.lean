import TimeTravelZF.LinkVaultDynamicProjectInduction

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
def applyObject
    (old : Shadow.Tracked Δ driver p i g s (unaryCell 7 (pair f b) ctx l)
      ctx pc w xs a book log refs kids vault zs shelf)
    (negative : Proof Δ (mem ctx (neg (tagTerm 10 f))))
    (pos : Proof Δ (mem ctx (Exit.premise l)))
    (prem : Proof Δ (.eq (Exit.premise l) (Inst.result f b))) :
    let t := pick ctx a (neg (tagTerm 10 f))
    let r := pick ctx refs (neg (tagTerm 10 f))
    let y := sent (origin t) (instArg w b ctx xs l)
    let c := envelope (sourceF r) y (bodyTree t r (pick ctx kids (Exit.premise l)))
    let v := Exit.branch (counter t) (Annotation.frame t)
    let z := node (tagTerm 10 (numeric w f)) (pick ctx zs (Exit.premise l)) .zero
    Shadow.Tracked Δ driver p (.unary .succ i) (tripMoves g t) (returnsTo s t)
      (Annotation.left t) (push (sourceF r) (context r)) (.unary .succ (counter t))
      v (push y (Annotation.deps t))
      (push (note c) (notes r)) book log (push (pointer c) (children r))
      (push c (Env.get vault (Links.number r))) vault
      (push z (Env.get shelf (Links.number r))) shelf := by
  let t := pick ctx a (neg (tagTerm 10 f))
  let r := pick ctx refs (neg (tagTerm 10 f))
  let y := sent (origin t) (instArg w b ctx xs l)
  let base := old.current.guarded
  have back := Frozen.access base.ok base.archive base.state.live.state.run.active negative
  have hit := Proof.conjLeft back
  have eq := Proof.conjRight (Proof.conjRight hit)
  have tag := (Proof.conjLeft (weak eq)).symmEq.eqTrans (headEq _ _)
  have same := Links.join (formulaEq prem) (Signature.reverse (Signature.rename instantiateIndex f b))
  have matchBody := Signature.unbind
    (Links.join eq (formulaEq (receiverShape hit)))
  have via := Route.transport (keyData t) (Annotation.page t) (origin t)
    (Cert.lookup base.state.live.certs pos) (Links.join same matchBody) (Shadow.lookup old.current.labels pos)
  have label := (object true f (Env.nums w)).symmEq.eqTrans (Proof.conjRight (Proof.conjRight back))
  have body := (Frozen.codeEq (w := w) (v := w) (.refl _) prem).eqTrans
    (Project.invariant instantiateIndex f b w).symmEq
  have head := objectSeal (x := y) tag (Shadow.change body via)
  have guarded := (base.state.quoteInstance negative pos same).2.2
  exact ⟨⟨⟨guarded, Frozen.insert (j := 10) (by decide) (by decide) tag (.conjLeft (.conjRight back)) _ _, base.archive⟩,
    Shadow.add (Storage.fetch old.history hit) (Shadow.change label head)⟩,old.history⟩
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
