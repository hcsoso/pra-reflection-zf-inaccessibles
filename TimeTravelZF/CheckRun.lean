import TimeTravelZF.CheckDraw

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

/-- The top-level denial checks cover the current physical input list.
Frozen environments and the other evidence constructors need their own checks. -/
structure Checked (Δ : List (Formula n)) (driver : Program 4)
    (p i g s x ctx pc w xs a : Term n) where
  state : Funding.Ready Δ driver p i g s x pc w xs
  inputs : Proof Δ (aligned Annotation.test (Annotation.world ((source driver).budget p) p s) ctx xs a)

variable {driver : Program 4}

def start (driver : Program 4) (p : Term n) :
    let N := (source driver).budget p
    Checked Δ driver p .zero .zero (Anchor.initial N) (Reindex.root p) .zero
      .zero Reindex.emptyFrame .zero .zero :=
  ⟨Funding.beginRun driver p,initial _ _⟩

def Checked.change (old : Checked Δ driver p i g s x ctx pc w xs a)
    (e : Proof Δ (.eq x y)) : Checked Δ driver p i g s y ctx pc w xs a :=
  ⟨old.state.change e,old.inputs⟩

def Checked.right (old : Checked Δ driver p i g s (cutCell f ctx l r) ctx pc w xs a) :
    let N := (source driver).budget p
    Checked Δ driver p (.unary .succ i) (Exit.moves s g) (Exit.dst N s g)
      r (push (neg f) ctx) (.binary skipLeft pc l) w (Exit.saved N s g (Exit.branch pc w) xs)
      (push (Annotation.token N s g pc w xs l) a) :=
  ⟨old.state.right,Annotation.cut old.state old.inputs⟩

def Checked.keep (old : Checked Δ driver p i g s (unaryCell 1 h ctx l) ctx pc w xs a)
    (sub : Proof Δ (Travel.sub h ctx)) :
    let N := (source driver).budget p
    Checked Δ driver p (.unary .succ i) (moveList g s) (board N g s) l h pc w
      (Reindex.subset ctx h xs) (Reindex.subset ctx h a) :=
  ⟨old.state.keep,Annotation.draw (index s g) .zero (Inputs.keep old.inputs sub)⟩

def Checked.clash (old : Checked Δ driver p i g s (clashAddr f ctx) ctx pc w xs a)
    (negative : Proof Δ (mem ctx (neg f))) (positive : Proof Δ (mem ctx f)) :
    let t := pick ctx a (neg f)
    let y := Annotation.keyDot t
    let z := Annotation.markDot t
    let j := Annotation.origin t
    Funding.Ready Δ driver p (.unary .succ i) (push (Travel.move y z y z j) g)
      (result s (Annotation.keyData t) (Annotation.markData t) (Annotation.page t) (Annotation.pivot t) j z)
      (Annotation.left t) (.unary .succ (Annotation.counter t))
      (Exit.branch (Annotation.counter t) (Annotation.frame t))
      (shifted (pick ctx xs f) j (Annotation.deps t)) :=
  Annotation.clash old.state old.inputs negative positive

end TreeScan.Travel.Inputs

end TimeTravelZF.Aux.Replay.Numeric.Internal
