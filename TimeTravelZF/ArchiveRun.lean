import TimeTravelZF.ArchiveGrowth

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past : Term n}

namespace Ledger

structure State (Δ : List (Formula n)) (driver : Program 4)
    (p i g s x ctx pc w xs a book : Term n) where
  checked : Checked Δ driver p i g s x ctx pc w xs a
  pages : Proof Δ (valid ((source driver).budget p) p s book)

variable {driver : Program 4} {book ann : Term n}

def start (driver : Program 4) (p : Term n) :
    let N := (source driver).budget p
    State Δ driver p .zero .zero (Anchor.initial N) (Reindex.root p) .zero
      .zero Reindex.emptyFrame .zero .zero .zero :=
  ⟨Inputs.start driver p,Entries.nil _ _⟩

def State.right (old : State Δ driver p i g s (cutCell f ctx l r) ctx pc w xs a book) :
    let N := (source driver).budget p
    State Δ driver p (.unary .succ i) (Exit.moves s g) (Exit.dst N s g) r (push (neg f) ctx)
      (.binary skipLeft pc l) w (Exit.saved N s g (Exit.branch pc w) xs)
      (push (token N s g pc w xs l) a) (insert N s g ctx xs a book) :=
  ⟨old.checked.right,store g old.pages old.checked.inputs⟩

def State.keep (old : State Δ driver p i g s (unaryCell 1 h ctx l) ctx pc w xs a book)
    (sub : Proof Δ (Travel.sub h ctx)) :
    let N := (source driver).budget p
    State Δ driver p (.unary .succ i) (moveList g s) (board N g s) l h pc w
      (Reindex.subset ctx h xs) (Reindex.subset ctx h a) book :=
  ⟨old.checked.keep sub,draw (index s g) .one old.pages⟩

def refers (book t k h ann : Term n) :=
  Travel.slot book k (entry (Annotation.page t) h (Annotation.deps t) ann)

def State.clash (old : State Δ driver p i g s (clashAddr f ctx) ctx pc w xs a book)
    (negative : Proof Δ (mem ctx (neg f))) (positive : Proof Δ (mem ctx f))
    (ref : Proof Δ (refers book (pick ctx a (neg f)) k h ann)) :
    let t := pick ctx a (neg f)
    let y := keyDot t
    let z := markDot t
    let j := origin t
    State Δ driver p (.unary .succ i) (push (Travel.move y z y z j) g)
      (result s (keyData t) (markData t) (Annotation.page t) (Annotation.pivot t) j z)
      (Annotation.left t) (push f h) (.unary .succ (counter t)) (Exit.branch (counter t) (Annotation.frame t))
      (shifted (pick ctx xs f) j (Annotation.deps t))
      (push (moved (keyData t) (Annotation.page t) (pick ctx a f)) ann) book :=
  ⟨Archive.clash old.checked negative positive (get old.pages ref),trip _ _ _ _ _ _ old.pages⟩

end Ledger

end TreeScan.Travel.Inputs.Archive

end TimeTravelZF.Aux.Replay.Numeric.Internal
