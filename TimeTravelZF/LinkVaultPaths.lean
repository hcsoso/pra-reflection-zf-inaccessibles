import TimeTravelZF.LinkVaultGraph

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
variable {driver : Program 4} {R : Formula n}
open Separate.Leaf (transKeys edgeKeys)

def transFacts (en : Proof Δ (enabled (Separate.Leaf.rule 10 transKeys) Replace.scanner x ctx)) :
    let d := argument x
    Proof Δ (.conj (.eq x (Funding.terminal 10 d ctx))
      (.conj (mem ctx (tagTerm 2 (pair (fst d) (fst (snd d)))))
        (.conj (mem ctx (tagTerm 2 (pair (fst (snd d)) (snd (snd d)))))
          (mem ctx (neg (tagTerm 2 (transData d))))))) := by
  let d := argument x
  let ys : Fin 1 → Term n := Fin.cases d Fin.elim0
  have left : Proof Δ (.eq (.app .leftCode ys) (fst d)) := .refl _
  have right : Proof Δ (.eq (.app .rightCode ys) (snd d)) := .refl _
  have mid := unaryComp .leftCode _ ys right
  have last := unaryComp .rightCode _ ys right
  have info := Separate.Leaf.elim en
  have keys := Proof.conjRight info
  have tail := Proof.conjRight keys
  have first := Separate.Leaf.tag 2 left mid
  have second := Separate.Leaf.tag 2 mid last
  have target := fixedEq 8 (Separate.Leaf.tag 2 left last)
  exact .conjIntro (.conjLeft info) (.conjIntro
    (memberBridge ((mapTwo .contextMember (.refl ctx) first.symmEq).eqTrans (.conjLeft keys)))
    (.conjIntro (memberBridge ((mapTwo .contextMember (.refl ctx) second.symmEq).eqTrans (.conjLeft tail)))
      (memberBridge ((mapTwo .contextMember (.refl ctx) target.symmEq).eqTrans
        (.conjLeft (.conjRight tail))))))

def edgeFacts (en : Proof Δ (enabled (Separate.Leaf.rule 11 edgeKeys) Replace.scanner x ctx)) :
    let d := argument x
    Proof Δ (.conj (.eq x (Funding.terminal 11 d ctx))
      (.conj (mem ctx (tagTerm 1 d)) (mem ctx (neg (tagTerm 2 d))))) := by
  let d := argument x
  let ys : Fin 1 → Term n := Fin.cases d Fin.elim0
  have left : Proof Δ (.eq (.app .leftCode ys) (fst d)) := .refl _
  have right : Proof Δ (.eq (.app .rightCode ys) (snd d)) := .refl _
  have data := (binaryComp .pairCode _ _ ys left right).eqTrans (PairRange.allPairs d)
  have info := Separate.Leaf.elim en
  have keys := Proof.conjRight info
  exact .conjIntro (.conjLeft info) (.conjIntro
    (memberBridge ((mapTwo .contextMember (.refl ctx) (fixedEq 1 data).symmEq).eqTrans (.conjLeft keys)))
    (memberBridge ((mapTwo .contextMember (.refl ctx) (fixedEq 8 (fixedEq 2 data)).symmEq).eqTrans
      (.conjLeft (.conjRight keys)))))

def applyTrans (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (step : Next Δ driver p i R) :
    Proof Δ (.imp (enabled (Separate.Leaf.rule 10 transKeys) Replace.scanner x ctx) R) := by
  let F := enabled (Separate.Leaf.rule 10 transKeys) Replace.scanner x ctx
  have info := transFacts (branchAssumption (Δ := Δ) F)
  have st := (old.extend F).rewrite (Proof.conjLeft info)
  exact .impIntro (step (st.graph (q := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (transArgs _ _ _ _) (.conjRight (.conjRight (.conjRight info)))))

def applyEdge (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (step : Next Δ driver p i R) :
    Proof Δ (.imp (enabled (Separate.Leaf.rule 11 edgeKeys) Replace.scanner x ctx) R) := by
  let F := enabled (Separate.Leaf.rule 11 edgeKeys) Replace.scanner x ctx
  have info := edgeFacts (branchAssumption (Δ := Δ) F)
  have st := (old.extend F).rewrite (Proof.conjLeft info)
  exact .impIntro (step (st.graph (q := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (edgeArgs _ _ _ _) (.conjRight (.conjRight info))))
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
