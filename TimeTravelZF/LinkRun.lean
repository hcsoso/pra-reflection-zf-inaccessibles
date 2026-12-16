import TimeTravelZF.LinkTransfer

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

structure Tracked (Δ : List (Formula n)) (driver : Program 4)
    (p i g s x ctx pc w xs a book log refs : Term n) where
  state : Ledger.State Δ driver p i g s x ctx pc w xs a book
  history : Proof Δ (History.consistent book log)
  active : Proof Δ (availableNow log ctx a refs)

variable {driver : Program 4}

def start (driver : Program 4) (p : Term n) :
    let N := (source driver).budget p
    Tracked Δ driver p .zero .zero (Anchor.initial N) (Reindex.root p) .zero
      .zero Reindex.emptyFrame .zero .zero .zero .zero .zero :=
  ⟨Ledger.start driver p,History.empty,Inputs.initial _ _⟩

def Tracked.right (old : Tracked Δ driver p i g s (cutCell f ctx l r) ctx pc w xs a book log refs) :
    let N := (source driver).budget p
    Tracked Δ driver p (.unary .succ i) (Exit.moves s g) (Exit.dst N s g) r (push (neg f) ctx)
      (.binary skipLeft pc l) w (Exit.saved N s g (Exit.branch pc w) xs)
      (push (token N s g pc w xs l) a) (Ledger.insert N s g ctx xs a book)
      (add N s g f ctx pc w xs l a refs log) (push (ref (size log) f ctx a refs) refs) :=
  ⟨old.state.right,History.store _ _ _ _ old.history old.active,cut _ _ _ _ _ _ _ _ old.active⟩

def Tracked.keep (old : Tracked Δ driver p i g s (unaryCell 1 h ctx l) ctx pc w xs a book log refs)
    (sub : Proof Δ (Travel.sub h ctx)) :
    let N := (source driver).budget p
    Tracked Δ driver p (.unary .succ i) (moveList g s) (board N g s) l h pc w
      (Reindex.subset ctx h xs) (Reindex.subset ctx h a) book log (Reindex.subset ctx h refs) :=
  ⟨old.state.keep sub,old.history,Inputs.keep old.active sub⟩

/-- Both the saved environment and the index of its ledger entry are
recovered from the same first-match selection as the physical denial. -/
def Tracked.clash (old : Tracked Δ driver p i g s (clashAddr f ctx) ctx pc w xs a book log refs)
    (negative : Proof Δ (mem ctx (neg f))) (positive : Proof Δ (mem ctx f)) :
    let t := pick ctx a (neg f)
    let r := pick ctx refs (neg f)
    let y := keyDot t
    let z := markDot t
    let j := origin t
    Tracked Δ driver p (.unary .succ i) (push (Travel.move y z y z j) g)
      (result s (keyData t) (markData t) (Annotation.page t) (Annotation.pivot t) j z)
      (Annotation.left t) (push (sourceF r) (context r)) (.unary .succ (counter t))
      (Exit.branch (counter t) (Annotation.frame t)) (shifted (pick ctx xs f) j (Annotation.deps t))
      (push (moved (keyData t) (Annotation.page t) (pick ctx a f)) (notes r)) book log
      (push (pick ctx refs f) (children r)) := by
  have link := choose old.active negative
  have info := History.fetch old.history link
  have same := Proof.conjRight (Proof.conjRight link)
  have saved := Ledger.get old.state.pages (Proof.conjLeft info)
  have src := Annotation.choose old.state.checked.inputs negative
  exact ⟨⟨Archive.clashAs old.state.checked src saved positive (weak same),
    Ledger.trip _ _ _ _ _ _ old.state.pages⟩,old.history,
    resume _ _ old.active positive same (.conjRight info)⟩

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
