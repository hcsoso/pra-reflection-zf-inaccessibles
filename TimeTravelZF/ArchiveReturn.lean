import TimeTravelZF.ArchiveGuard

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past : Term n}

variable {driver : Program 4} {key frame deps ann : Term n}

def rebuild (caller : Proof Δ (Denials.usable N p s y z j b d u v key f l))
    (history : Proof Δ (frozen N p s u h deps ann))
    (arg : Proof Δ (row Annotation.test (world N p s) f x t)) :
    Proof Δ (env N p (result s b d u v j z) (push f h) (shifted x j deps)
      (push (moved b u t) ann)) :=
  extend (recover _ _ _ _ _ history) (carry caller arg)

def clashWith (old : Checked Δ driver p i g s (clashAddr f ctx) ctx pc w xs a)
    (src : Proof Δ (Denials.chosen ((source driver).budget p) p s ctx xs
      y z j b d u v key f l frame deps))
    (history : Proof Δ (frozen ((source driver).budget p) p s u h deps ann))
    (positive : Proof Δ (mem ctx f)) :
    Checked Δ driver p (.unary .succ i) (push (Travel.move y z y z j) g)
      (result s b d u v j z) l (push f h) (.unary .succ key) (Exit.branch key frame)
      (shifted (pick ctx xs f) j deps) (push (moved b u (pick ctx a f)) ann) := by
  have pos := select old.inputs positive
  exact ⟨Denials.clash old.state src (.conjLeft pos),
    rebuild (.conjRight (.conjRight src)) history (.conjRight (.conjRight pos))⟩

def clash (old : Checked Δ driver p i g s (clashAddr f ctx) ctx pc w xs a)
    (negative : Proof Δ (mem ctx (neg f))) (positive : Proof Δ (mem ctx f))
    (history : let t := pick ctx a (neg f)
               Proof Δ (frozen ((source driver).budget p) p s (Annotation.page t) h (Annotation.deps t) ann)) :
    let t := pick ctx a (neg f)
    let y := keyDot t
    let z := markDot t
    let j := origin t
    Checked Δ driver p (.unary .succ i) (push (Travel.move y z y z j) g)
      (result s (keyData t) (markData t) (Annotation.page t) (Annotation.pivot t) j z)
      (Annotation.left t) (push f h) (.unary .succ (counter t)) (Exit.branch (counter t) (Annotation.frame t))
      (shifted (pick ctx xs f) j (Annotation.deps t))
      (push (moved (keyData t) (Annotation.page t) (pick ctx a f)) ann) :=
  clashWith old (Annotation.choose old.inputs negative) history positive

end TreeScan.Travel.Inputs.Archive

end TimeTravelZF.Aux.Replay.Numeric.Internal
