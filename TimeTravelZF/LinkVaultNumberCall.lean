import TimeTravelZF.LinkVaultNumberOpen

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
def numArg (w b ctx xs r : Term n) :=
  tagTerm 4 (pair (.binary numberAt w b) (Exit.get ctx xs (Exit.premise r)))

def resumeNum (state : Proof Δ (onTape N p i g s (child (unaryCell 9 (pair f b) ctx r) pc w xs)))
    (sel : Proof Δ (selected ctx xs (neg (tagTerm 11 f)) (denial y t frame deps)))
    (ret : Return Δ N s y t j a d u v y) :
    Proof Δ (onTape N p (.unary .succ i) (push (Travel.move y t y t j) g)
      (result s a d u v j t) (Exit.next (tableAt p) frame deps (numArg w b ctx xs r) j)) := by
  have e := Exit.project (Δ := Δ) .one 9 (pair f b) ctx r .zero pc w xs
  have ok := Proof.conjLeft (Proof.conjRight state)
  have out := Exit.numberStep (tableAt p) ok e sel ret
  exact Reindex.progress state (q := 9) (by decide)
    (liveControl .one 9 (pair f b) ctx r .zero pc w xs) e.tag out

def readyNum (old : Funding.Ready Δ driver p i g s (unaryCell 9 (pair f b) ctx r) pc w xs)
    (src : Proof Δ (Denials.chosen ((source driver).budget p) p s ctx xs
      y t j a d u v key (tagTerm 11 f) l frame deps)) :
    Funding.Ready Δ driver p (.unary .succ i) (push (Travel.move y t y t j) g)
      (result s a d u v j t) l (.unary .succ key) (Exit.branch key frame)
      (shifted (numArg w b ctx xs r) j deps) := by
  have q := Proof.conjRight src
  have use := Proof.conjRight q
  have back := resumeNum (pc := pc) (w := w) old.site.sync.state (.conjLeft q)
    (Denials.useLive (.conjRight use))
  exact (Denials.rowOf (.conjLeft use)).resume (old.site.sync.forward back)

def sealNumber (tag : Proof Δ (.eq (hd f) (.numeral 11)))
    (form : Proof Δ (.eq x (tagTerm 4 (pair a b))))
    (child : Proof Δ (Cert.valid s (scope log) (tl f) b c)) :
    Proof Δ (Cert.valid s (scope log) f x (envelope f x c)) := by
  have miss : Proof Δ (Formula.eq (hd f) (.numeral 8)).neg :=
    .impIntro (.impElim (Anchor.distinct 11 8 (by decide))
      ((PRA.under _ tag.symmEq).eqTrans assumeEq))
  have no : Proof Δ (Formula.eq f (neg (tl f))).neg := by
    refine .impIntro (.impElim (PRA.under _ miss) ?_)
    exact (mapOne .leftCode (mapOne .pred assumeEq)).eqTrans (headEq _ _)
  have link : Proof Δ (row Links.test (scope log) f .zero .zero) :=
    Links.encode (.impIntro (.absurd (.impElim (PRA.under _ miss) assumeEq)))
  have data := (mapOne .rightCode (mapOne .pred form)).eqTrans (tailEq _ _)
  have actual := ((mapOne .rightCode data).eqTrans (pairFields.right _ _)).symmEq
  have rebuilt := form.eqTrans (mapTwo .nodeCode (.refl _)
    ((PairRange.allPairs (tl x)).eqTrans data).symmEq)
  exact make (.conjIntro (Archive.other s x .zero no) (.conjIntro link
    (.conjIntro (.impIntro (.absurd (.impElim (Anchor.distinct 11 9 (by decide))
      ((PRA.under _ tag.symmEq).eqTrans assumeEq))))
      (.conjIntro
        (.impIntro (.absurd (.impElim (Anchor.distinct 11 10 (by decide))
          ((PRA.under _ tag.symmEq).eqTrans assumeEq))))
        (.impIntro (PRA.under _ (.conjIntro rebuilt (relabel (.refl _) actual child))))))))
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
