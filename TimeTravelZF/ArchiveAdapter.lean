import TimeTravelZF.ArchiveMatch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past : Term n}

variable {driver : Program 4} {key frame deps ann orig : Term n}

/-- The returned head is checked at the saved formula orig. The live
lookup still takes place at the caller's f. -/
def clashAs (old : Checked Δ driver p i g s (clashAddr f ctx) ctx pc w xs a)
    (src : Proof Δ (Denials.chosen ((source driver).budget p) p s ctx xs
      y z j b d u v key f l frame deps))
    (history : Proof Δ (frozen ((source driver).budget p) p s u h deps ann))
    (positive : Proof Δ (mem ctx f)) (same : Proof Δ (agrees f orig)) :
    Checked Δ driver p (.unary .succ i) (push (Travel.move y z y z j) g)
      (result s b d u v j z) l (push orig h) (.unary .succ key) (Exit.branch key frame)
      (shifted (pick ctx xs f) j deps) (push (moved b u (pick ctx a f)) ann) := by
  have pos := select old.inputs positive
  have head := carry (Proof.conjRight (Proof.conjRight src)) (Proof.conjRight (Proof.conjRight pos))
  exact ⟨Denials.clash old.state src (.conjLeft pos),
    extend (recover _ _ _ _ _ history) (retarget same head)⟩

def existentialRow (body s x t : Term n) :
    Proof Δ (row Annotation.test s (tagTerm 10 body) x t) := by
  apply other
  refine .impIntro ?_
  have e : Proof (.eq (tagTerm 10 body) (neg (tl (tagTerm 10 body))) :: Δ)
      (.eq (tagTerm 10 body) (neg (tl (tagTerm 10 body)))) := assumeEq
  have eq := (headEq (.numeral 10) body).symmEq.eqTrans
    ((mapOne .leftCode (mapOne .pred e)).eqTrans (headEq _ _))
  have pos := diffLive (x := .numeral 10) (y := .numeral 8)
    (Δ := .eq (tagTerm 10 body) (neg (tl (tagTerm 10 body))) :: Δ)
    (withinNext (withinSelf _))
  exact .impElim pos ((mapTwo .sub eq (.refl _)).eqTrans (diffSelf _))

def bank (old : Checked Δ driver p i g s (Funding.terminal 21 .zero ctx) ctx pc w xs a)
    (src : Proof Δ (Denials.chosen ((source driver).budget p) p s ctx xs
      y z j b d u v key Fresh.banks l frame deps))
    (history : Proof Δ (frozen ((source driver).budget p) p s u h deps ann)) :
    let N := (source driver).budget p
    Checked Δ driver p (.unary .succ i) (push (Travel.move y z y z j) (Multi.bankMoves s g))
      (result (Multi.bankBoard N s g) b d u v j z) l (push Fresh.banks h)
      (.unary .succ key) (Exit.branch key frame)
      (shifted (Multi.bankArg (Birth.count s)) j deps) (push .zero ann) := by
  have first := waitDraw (index s g) (.numeral 3) history
  have second := waitDraw (Multi.bankBase s) .one first
  exact ⟨Denials.bank old.state src,extend (recover _ _ _ _ _ second) (existentialRow _ _ _ _)⟩

def common (old : Checked Δ driver p i g s (Funding.terminal 17 (pair x t) ctx) ctx pc w xs a)
    (src : Proof Δ (Denials.chosen ((source driver).budget p) p s ctx xs
      y z j b d u v key (Multi.commonTarget x t) l frame deps))
    (history : Proof Δ (frozen ((source driver).budget p) p s u h deps ann)) :
    let N := (source driver).budget p
    Checked Δ driver p (.unary .succ i) (push (Travel.move y z y z j) (moveList g s))
      (result (board N g s) b d u v j z) l (push (Multi.commonTarget x t) h)
      (.unary .succ key) (Exit.branch key frame)
      (shifted (Multi.commonArg (Birth.count s)) j deps) (push .zero ann) :=
  ⟨Denials.common old.state src,extend (recover _ _ _ _ _ (waitDraw (index s g) .one history))
    (existentialRow _ _ _ _)⟩

end TreeScan.Travel.Inputs.Archive

end TimeTravelZF.Aux.Replay.Numeric.Internal
