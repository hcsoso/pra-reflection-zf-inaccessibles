import TimeTravelZF.LinkBookRename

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
variable {driver : Program 4}
def sendQuoted (same : Proof Δ (compatible h f)) (call : Proof Δ (Denials.usable N p s (keyDot t) (markDot t) (origin t)
      (keyData t) (markData t) (Annotation.page t) (Annotation.pivot t) (counter t)
      (tagTerm 10 f) (Annotation.left t)))
    (hit : Proof Δ (pointsTo log (size log) (tagTerm 10 f) t r))
    (old : Proof Δ (Cert.valid (world N p s) (scope log) h x c)) :
    Proof Δ (Cert.valid (world N p (returnsTo s t)) (scope log) (tl (sourceF r))
      (sent (origin t) x) (bodyTree t r c)) := by
  have grade := (Proof.conjRight same).eqTrans
    (Denials.binderRank 0 f).symmEq
  have matchBody := Signature.unbind
    (Links.join (Proof.conjRight (Proof.conjRight hit)) (formulaEq (receiverShape hit)))
  exact Transport.carry call old (Links.join same matchBody)
    (replaceBound (.refl _) grade.symmEq (withinSelf _))

def State.quoteInstance (old : State Δ driver p i g s (unaryCell 7 (pair f b) ctx l) ctx pc w xs a book log refs kids vault)
    (negative : Proof Δ (mem ctx (neg (tagTerm 10 f))))
    (pos : Proof Δ (mem ctx (Exit.premise l)))
    (same : Proof Δ (compatible (Exit.premise l) f)) :
    let t := pick ctx a (neg (tagTerm 10 f))
    let r := pick ctx refs (neg (tagTerm 10 f))
    let y := sent (origin t) (instArg w b ctx xs l)
    let c := envelope (sourceF r) y (bodyTree t r (pick ctx kids (Exit.premise l)))
    Proof Δ (Cert.valid (world ((source driver).budget p) p (returnsTo s t)) (scope log)
      (tl (sourceF r)) (rhs y) (lhs c)) ×
    Proof Δ (.eq y (tagTerm 3 (pair (plus (.unary .succ (origin t)) (.binary objectAt w b))
      (sent (origin t) (Exit.get ctx xs (Exit.premise l)))))) ×
    State Δ driver p (.unary .succ i) (tripMoves g t) (returnsTo s t)
      (Annotation.left t) (push (sourceF r) (context r)) (.unary .succ (counter t))
      (Exit.branch (counter t) (Annotation.frame t)) (push y (Annotation.deps t))
      (push (note c) (notes r)) book log (push (pointer c) (children r))
      (push c (Env.get vault (number r))) vault := by
  have run := old.live.state.run
  have key := Annotation.choose run.state.checked.inputs negative
  have link := Links.choose run.active negative
  have tag := (Proof.conjLeft (weak (Proof.conjRight (Proof.conjRight link)))).symmEq.eqTrans (headEq _ _)
  have carried := sendQuoted same (Proof.conjRight (Proof.conjRight key)) link (Cert.lookup old.live.certs pos)
  have out := instanceOutput (Δ := Δ) w b ctx xs l (origin (pick ctx a (neg (tagTerm 10 f))))
  have body := (mapOne .rightCode ((mapOne .rightCode (mapOne .pred out)).eqTrans (tailEq _ _))).eqTrans
    (pairFields.right _ _)
  exact ⟨Transport.replaceTree ((mapOne .leftCode (tailEq _ _)).eqTrans (pairFields.left _ _))
      (relabel (.refl _) body.symmEq carried), out, old.receive link
    (readyInstance run.state.checked.state key) (sealInstance tag out carried)⟩
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
