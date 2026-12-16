import TimeTravelZF.LinkVaultBranches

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
variable {driver : Program 4} {key frame deps : Term n}

def instFacts (en : Proof Δ (enabled Inst.rule Replace.scanner x ctx)) :
    let b := fst (argument x)
    let idx := snd (argument x)
    Proof Δ (.conj (.eq x (unaryCell 7 (pair b idx) ctx (lhs x)))
      (.conj (mem ctx (neg (tagTerm 10 b)))
        (.conj (mem ctx (Exit.premise (lhs x))) (.eq (Exit.premise (lhs x)) (Inst.result b idx))))) := by
  have opened := Inst.openRule en
  have e := (PairRange.allPairs (Δ := Δ) (argument x)).symmEq
  have ef := (mapTwo Inst.principal e (.refl ctx)).eqTrans (Inst.principalEq _ _ _)
  have ec := (mapTwo Inst.child e (.refl ctx)).eqTrans (Inst.childEq _ _ _)
  have info := unaryElim (j := 7) (principal := Inst.principal) (child := Inst.child)
    (Proof.conjRight opened) ef ec
  have body := Inst.suppliedEq (Proof.conjLeft (TreeScan.recover (Proof.conjRight (Proof.conjRight info))))
  have cell := (Proof.conjLeft info).eqTrans (mapTwo .nodeCode (mapTwo .pairCode (.refl .one)
    (mapTwo .pairCode (mapTwo .nodeCode (.refl (.numeral 7)) e) (.refl ctx))) (.refl _))
  exact .conjIntro cell (.conjIntro (memberBridge (.conjLeft (.conjRight info)))
    (.conjIntro (memberBridge (.conjLeft opened)) body))

def instArg (w b ctx xs r : Term n) :=
  tagTerm 3 (pair (.binary objectAt w b) (Exit.get ctx xs (Exit.premise r)))

def resumeInstance (state : Proof Δ (onTape N p i g s (child (unaryCell 7 (pair f b) ctx r) pc w xs)))
    (sel : Proof Δ (selected ctx xs (neg (tagTerm 10 f)) (denial y t frame deps)))
    (ret : Return Δ N s y t j a d u v y) :
    Proof Δ (onTape N p (.unary .succ i) (push (Travel.move y t y t j) g)
      (result s a d u v j t) (Exit.next (tableAt p) frame deps (instArg w b ctx xs r) j)) := by
  have e := Exit.project (Δ := Δ) .one 7 (pair f b) ctx r .zero pc w xs
  have ok := Proof.conjLeft (Proof.conjRight state)
  have out := Exit.objectStep (tableAt p) ok e sel ret
  exact Reindex.progress state (q := 7) (by decide)
    (liveControl .one 7 (pair f b) ctx r .zero pc w xs) e.tag out

def readyInstance (old : Funding.Ready Δ driver p i g s (unaryCell 7 (pair f b) ctx r) pc w xs)
    (src : Proof Δ (Denials.chosen ((source driver).budget p) p s ctx xs
      y t j a d u v key (tagTerm 10 f) l frame deps)) :
    Funding.Ready Δ driver p (.unary .succ i) (push (Travel.move y t y t j) g)
      (result s a d u v j t) l (.unary .succ key) (Exit.branch key frame)
      (shifted (instArg w b ctx xs r) j deps) := by
  have q := Proof.conjRight src
  have use := Proof.conjRight q
  have back := resumeInstance (pc := pc) (w := w) old.site.sync.state (.conjLeft q)
    (Denials.useLive (.conjRight use))
  exact (Denials.rowOf (.conjLeft use)).resume (old.site.sync.forward back)
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
