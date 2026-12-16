import TimeTravelZF.CheckRun

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past : Term n}

/-- Check the archived board using the current archive. No update to
the physical scheduler or its archive is performed by this pairing. -/
def view (s u : Term n) := pair (fst s) u

def points (s u : Term n) : Proof Δ (.eq (dots (view s u)) (fst u)) :=
  mapOne .leftCode (pairFields.right _ _)

def graphEq (s u : Term n) :
    Proof Δ (.eq (graph (view s u)) (fst (fst (snd u)))) :=
  mapOne .leftCode (mapOne .leftCode (mapOne .rightCode (pairFields.right _ _)))

def takeOut (h : Proof Δ (Denials.live N (view s u) y t i b c past v f)) :
    Proof Δ (Denials.held N (fst s) (fst u) y t i b c past v f) :=
  Denials.rebase (.conjLeft h)
    (fun e => (mapTwo Lists.lookup (points _ _).symmEq (.refl _)).eqTrans e)
    (fun e => (mapTwo Lists.lookup (points _ _).symmEq (.refl _)).eqTrans e)
    (fun e => (mapTwo Lists.lookup (pairFields.left _ _).symmEq (.refl _)).eqTrans e)

def putBack (h : Proof Δ (Denials.held N (fst s) (fst u) y t i b c past v f))
    (self : Proof Δ (mem (fst (fst (snd u))) (pair y y))) :
    Proof Δ (Denials.live N (view s u) y t i b c past v f) :=
  .conjIntro (Denials.rebase h
    (fun e => (mapTwo Lists.lookup (points _ _) (.refl _)).eqTrans e)
    (fun e => (mapTwo Lists.lookup (points _ _) (.refl _)).eqTrans e)
    (fun e => (mapTwo Lists.lookup (pairFields.left _ _) (.refl _)).eqTrans e))
    (Grid.changeMem (graphEq _ _) self)

def selfOnPage (h : Proof Δ (Denials.live N (view s u) y t i b c past v f)) :
    Proof Δ (mem (fst (fst (snd u))) (pair y y)) :=
  Grid.changeMem (graphEq s u).symmEq (.conjRight h)

def Link (N s out : Term n) := ∀ {Γ : List (Formula n)} {y t i b c past v f : Term n},
    Proof Γ (Denials.live N s y t i b c past v f) →
    Proof Γ (Denials.live N out y t i b c past v f)

def capture (N s g : Term n) : Link N s (view (Exit.dst N s g) (Exit.page N s g)) := by
  intro Γ y t i b c past v f h
  have kept := Denials.freeze g (Proof.conjLeft h)
  exact putBack kept (Birth.liveRefl (N := N) (s := Exit.start N s g) (t := .zero)
    (a := b) (.conjLeft kept))

def draw (N s u x k : Term n) : Link N (view s u) (view (Birth.output N s x k) u) := by
  intro Γ y t i b c past v f h
  exact putBack (Denials.archivedDraw x k (takeOut h)) (selfOnPage h)

def trip (N s u a d w r j z : Term n) : Link N (view s u) (view (result s a d w r j z) u) := by
  intro Γ y t i b c past v f h
  exact putBack (Denials.archivedTrip a d w r j z (takeOut h)) (selfOnPage h)

def resume (N s a d u v j z : Term n) : Link N (view s u) (result s a d u v j z) := by
  intro Γ y t i b c past pivot f h
  exact Denials.restore a d v j z (takeOut h)

end TreeScan.Travel.Inputs.Archive

end TimeTravelZF.Aux.Replay.Numeric.Internal
