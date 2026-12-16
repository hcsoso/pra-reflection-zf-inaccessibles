import TimeTravelZF.LinkVaultShadowSeal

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
def Tracked.quoteNumberInstance (A : F) (b : Num)
    (old : Tracked Δ driver p i g s (unaryCell 9 (pair (val (form A)) (val (num b))) ctx l)
      ctx pc w xs a book log refs kids vault zs shelf)
    (negative : Proof Δ (mem ctx (neg (tagTerm 11 (val (form A))))))
    (pos : Proof Δ (mem ctx (Exit.premise l)))
    (prem : Proof Δ (.eq (Exit.premise l) (val (form (A.instN b))))) :
    let t := pick ctx a (neg (tagTerm 11 (val (form A))))
    let r := pick ctx refs (neg (tagTerm 11 (val (form A))))
    let y := sent (origin t) (numArg w (val (num b)) ctx xs l)
    let c := envelope (sourceF r) y (bodyTree t r (pick ctx kids (Exit.premise l)))
    let v := Exit.branch (counter t) (Annotation.frame t)
    let z := node (tagTerm 11 (Library.Partial.label w 1 A)) (pick ctx zs (Exit.premise l)) .zero
    Tracked Δ driver p (.unary .succ i) (tripMoves g t) (returnsTo s t)
      (Annotation.left t) (push (sourceF r) (context r)) (.unary .succ (counter t))
      v (push y (Annotation.deps t))
      (push (note c) (notes r)) book log (push (pointer c) (children r))
      (push c (Env.get vault (Links.number r))) vault
      (push z (Env.get shelf (Links.number r))) shelf := by
  let t := pick ctx a (neg (tagTerm 11 (val (form A))))
  let r := pick ctx refs (neg (tagTerm 11 (val (form A))))
  let y := sent (origin t) (numArg w (val (num b)) ctx xs l)
  let base := old.current.guarded
  have back := Frozen.access base.ok base.archive base.state.live.state.run.active negative
  have hit := Proof.conjLeft back
  have eq := Proof.conjRight (Proof.conjRight hit)
  have tag := (Proof.conjLeft (weak eq)).symmEq.eqTrans (headEq _ _)
  have same := Links.join (formulaEq prem) (Signature.reverse (Signature.numbers A (ZF.push b Signed.Term.var)))
  have matchBody := Signature.unbindNumber
    (Links.join eq (formulaEq (numberReceiver hit)))
  have via := Route.transport (keyData t) (Annotation.page t) (origin t)
    (Cert.lookup base.state.live.certs pos) (Links.join same matchBody) (lookup old.current.labels pos)
  have source : Proof Δ (.eq (tagTerm 11 (val (form A))) (val (form (.exN A)))) :=
    (Library.Encode.tag 11 (Library.Encode.ident _)).symmEq
  have label := (labelEq w source).symmEq.eqTrans (Proof.conjRight (Proof.conjRight back))
  have head := numberSeal (q := Library.Partial.label w 1 A) (x := y) tag
    (change (instanceLabel w ctx xs l (origin t) b prem) via)
  have guarded := base.quoteNumberInstance negative pos same
  exact ⟨⟨guarded,
    add (Storage.fetch old.history hit) (change label head)⟩,old.history⟩

def Tracked.quoteInstance (A : F) (b : Nat)
    (old : Tracked Δ driver p i g s (unaryCell 7 (pair (val (form A)) (val (lit b))) ctx l)
      ctx pc w xs a book log refs kids vault zs shelf)
    (negative : Proof Δ (mem ctx (neg (tagTerm 10 (val (form A))))))
    (pos : Proof Δ (mem ctx (Exit.premise l)))
    (prem : Proof Δ (.eq (Exit.premise l) (val (form (A.inst b))))) :
    let t := pick ctx a (neg (tagTerm 10 (val (form A))))
    let r := pick ctx refs (neg (tagTerm 10 (val (form A))))
    let y := sent (origin t) (instArg w (val (lit b)) ctx xs l)
    let c := envelope (sourceF r) y (bodyTree t r (pick ctx kids (Exit.premise l)))
    let v := Exit.branch (counter t) (Annotation.frame t)
    let z := node (tagTerm 10 (Library.Partial.label w 0 A)) (pick ctx zs (Exit.premise l)) .zero
    Tracked Δ driver p (.unary .succ i) (tripMoves g t) (returnsTo s t)
      (Annotation.left t) (push (sourceF r) (context r)) (.unary .succ (counter t))
      v (push y (Annotation.deps t))
      (push (note c) (notes r)) book log (push (pointer c) (children r))
      (push c (Env.get vault (Links.number r))) vault
      (push z (Env.get shelf (Links.number r))) shelf := by
  let t := pick ctx a (neg (tagTerm 10 (val (form A))))
  let r := pick ctx refs (neg (tagTerm 10 (val (form A))))
  let y := sent (origin t) (instArg w (val (lit b)) ctx xs l)
  let base := old.current.guarded
  have back := Frozen.access base.ok base.archive base.state.live.state.run.active negative
  have hit := Proof.conjLeft back
  have eq := Proof.conjRight (Proof.conjRight hit)
  have tag := (Proof.conjLeft (weak eq)).symmEq.eqTrans (headEq _ _)
  have same := Links.join (formulaEq prem) (Signature.reverse (Signature.objects A (ZF.push b id)))
  have matchBody := Signature.unbind
    (Links.join eq (formulaEq (receiverShape hit)))
  have via := Route.transport (keyData t) (Annotation.page t) (origin t)
    (Cert.lookup base.state.live.certs pos) (Links.join same matchBody) (lookup old.current.labels pos)
  have source : Proof Δ (.eq (tagTerm 10 (val (form A))) (val (form (.ex A)))) :=
    (Library.Encode.tag 10 (Library.Encode.ident _)).symmEq
  have label := (labelEq w source).symmEq.eqTrans (Proof.conjRight (Proof.conjRight back))
  have body := (labelEq w prem).eqTrans (Library.Partial.renameLabel
    (w := w) (g := w) (.refl _) 0 (ZF.push b id) A)
  have head := objectSeal (x := y) tag (change body via)
  have guarded := (base.state.quoteInstance negative pos same).2.2
  exact ⟨⟨⟨guarded, Frozen.insert (j := 10) (by decide) (by decide) tag (.conjLeft (.conjRight back)) _ _, base.archive⟩,
    add (Storage.fetch old.history hit) (change label head)⟩,old.history⟩
end Shadow
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
