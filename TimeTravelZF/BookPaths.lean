import TimeTravelZF.LinkDispatch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
open Source.Clause (symmClosed congrClosed)

def closed {A : F} (d : Source.Closed A) : Stock.Entry := ⟨d.proof,[A]⟩
def saved (d : Replace.Saved) : Stock.Entry := ⟨d.tree.erase,d.gamma⟩

def book : Nat → Stock.Entry
  | 0 => closed Source.diagonalLeaf
  | 1 => closed symmClosed
  | 2 => closed (congrClosed .eq)
  | 3 => closed (congrClosed .mem)
  | 4 => saved Replace.rawBook
  | 5 => saved Replace.joinBook
  | j+6 => closed (Ax.leaf j)

/-- Terminal splits and instances do not enter their dummy clashes.
Only the two cut edges and the four unary descents need a site. -/
def paths : Tree → List (List Bool)
  | .cut _ l r => [] :: ((paths l).map (false :: ·) ++ (paths r).map (true :: ·))
  | .keep _ l | .unpack _ _ l | .witness _ l | .witnessN _ l =>
      [] :: (paths l).map (false :: ·)
  | _ => [[]]

theorem rootPath (t : Tree) : [] ∈ paths t := by cases t <;> simp [paths]

abbrev Key := Nat × List Bool
def interior (j : Nat) := Replay.lower (book j).tree (book j).ctx
def catalogue : List Key :=
  (List.range 13).flatMap fun j => (paths (interior j)).map (fun path => (j,path))

theorem listed (j : Nat) (p : List Bool) :
    (j,p) ∈ catalogue ↔ j < 13 ∧ p ∈ paths (interior j) := by
  simp [catalogue,List.mem_flatMap]

def stepP (side : Bool) (p : Program 3) :=
  (if side then rightCode else leftCode).apply₁ (bodyP p)

def follow : List Bool → Program 3 → Program 3
  | [], p => p
  | b :: bs, p => follow bs (stepP b p)

def base (j : Nat) : Program 3 :=
  lowerCode.apply₁ (ClosedUse.constant (Source.Quote.addr (book j).tree (book j).ctx))
def location (e : Key) := follow e.2 (base e.1)
def root (j : Nat) : Term n :=
  lowered (.binary (Source.Quote.addr (book j).tree (book j).ctx) .zero .zero)
def descend : List Bool → Term n → Term n
  | [], t => t
  | b :: bs, t => descend bs (if b then rhs t else lhs t)
def address (e : Key) : Term n := descend e.2 (root e.1)

def followEq {x : Term n} (bs : List Bool) {ys : Fin 3 → Term n} {p : Program 3}
    (h : Proof Δ (.eq (.app p ys) x)) :
    Proof Δ (.eq (.app (follow bs p) ys) (descend bs x)) := by
  match bs with
  | [] => exact h
  | b :: bs =>
    cases b
    · exact followEq bs (unaryComp .leftCode _ ys (moreEq h))
    · exact followEq bs (unaryComp .rightCode _ ys (moreEq h))
termination_by structural bs

def locationEq (e : Key) (ys : Fin 3 → Term n) :
    Proof Δ (.eq (.app (location e) ys) (address e)) :=
  followEq e.2 (unaryComp lowerCode _ ys (ClosedUse.constEq _ ys))
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
