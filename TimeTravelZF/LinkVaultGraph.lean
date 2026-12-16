import TimeTravelZF.LinkVaultDirect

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
variable {driver : Program 4} {op q : Nat}

def State.graph (old : State Δ driver p i g s (Funding.terminal op b ctx) ctx pc w xs a book log refs kids vault)
    (lo : 10 ≤ op) (hi : op < 17) (a8 : q ≠ 8) (a9 : q ≠ 9) (a10 : q ≠ 10) (a11 : q ≠ 11)
    (req : Proof Δ (supplies graphArgs op b ctx w xs (tagTerm q f) arg))
    (negative : Proof Δ (mem ctx (neg (tagTerm q f)))) :
    let t := pick ctx a (neg (tagTerm q f))
    let r := pick ctx refs (neg (tagTerm q f))
    let c := atomTree (sourceF r) (sent (origin t) arg)
    State Δ driver p (.unary .succ i) (tripMoves g t) (returnsTo s t)
      (Annotation.left t) (push (sourceF r) (context r)) (.unary .succ (counter t))
      (Exit.branch (counter t) (Annotation.frame t))
      (shifted arg (origin t) (Annotation.deps t))
      (push (note c) (notes r)) book log (push (pointer c) (children r))
      (push c (Env.get vault (number r))) vault := by
  have run := old.live.state.run
  have key := Annotation.choose run.state.checked.inputs negative
  have hit := Links.choose run.active negative
  have tag := (Proof.conjLeft (weak (Proof.conjRight (Proof.conjRight hit)))).symmEq.eqTrans (headEq _ _)
  exact old.receive hit (graphReady run.state.checked.state lo hi req key)
    (atomicInput _ _ _ (q := q) tag a8 a9 a10 a11)

def transData (d : Term n) := pair (fst d) (snd (snd d))

def graphRead {ys : Fin 3 → Term n} {key : Program 3}
    (g : Proof Δ (.eq (.app (.proj 1) ys) ctx))
    (slots : Proof Δ (.eq (.app (.proj 2) ys) (pair w xs)))
    (e : Proof Δ (.eq (.app key ys) f)) :
    Proof Δ (.eq (.app (readSlot.apply₃ (.proj 1) (rightCode.apply₁ (.proj 2)) key) ys)
      (Exit.get ctx xs f)) :=
  ternaryComp readSlot _ _ _ ys g (secondField slots) e

def transArgs (d ctx w xs : Term n) :
    Proof Δ (supplies graphArgs 10 d ctx w xs (tagTerm 2 (transData d)) pathArg) := by
  let ys := fieldsAt 10 d ctx w xs
  have op : Proof Δ (.eq (.app (.proj 0) ys) (tagTerm 10 d)) := .equation (.proj 0 ys)
  have tag := (firstEq op).eqTrans (headEq _ _)
  have body := (moreEq op).eqTrans (tailEq _ _)
  have data := binaryComp .pairCode _ _ ys (unaryComp .leftCode _ ys body)
    (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys body))
  exact takeLt 10 _ tag (binaryComp .pairCode _ _ ys
    (graphRead (.equation (.proj 1 ys)) (.equation (.proj 2 ys)) (fixedEq 8 (fixedEq 2 data)))
    (fixedEq 0 (numeralEquation ys 0)))

def edgeArgs (d ctx w xs : Term n) :
    Proof Δ (supplies graphArgs 11 d ctx w xs (tagTerm 2 d) pathArg) := by
  let ys := fieldsAt 11 d ctx w xs
  have op : Proof Δ (.eq (.app (.proj 0) ys) (tagTerm 11 d)) := .equation (.proj 0 ys)
  have tag := (firstEq op).eqTrans (headEq _ _)
  have data := (moreEq op).eqTrans (tailEq _ _)
  exact skipLt 11 0 _ tag (takeLt 11 _ tag (binaryComp .pairCode _ _ ys
    (graphRead (.equation (.proj 1 ys)) (.equation (.proj 2 ys)) (fixedEq 8 (fixedEq 2 data)))
    (fixedEq 0 (numeralEquation ys 0))))
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
