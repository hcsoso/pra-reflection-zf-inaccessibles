import TimeTravelZF.BoundarySupplyPicture

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Projection
open Travel.Agreement.ProofTree
open Prefix.Check (entries body project)
open Inputs.Archive
variable {ar log raw : Term n}


def saved (pages : Proof Δ (.eq (fst s) (archive k p)))
    (pos : Proof Δ (Inputs.inRange p .zero))
    (old : Proof Δ (Identity.archive k p)) (hi : Proof Δ (Inputs.inRange (fst s) i)) :
    Proof Δ (Color.Boards.board (Inputs.Archive.view s (Env.get (fst s) i))) := by
  have len := (mapOne Lists.size pages).eqTrans (View.mappedSize _ _ _)
  have hit := Inputs.available (g := p) (i := i) (replaceBound len (.refl _) hi)
  have eq := Inputs.value (lookup pages hit)
  exact board ((pairFields.left _ _).eqTrans pages) pos
    ((pairFields.right _ _).eqTrans eq) (Identity.page old hit)

def archived (pages : Proof Δ (.eq (fst s) (archive k p)))
    (pos : Proof Δ (Inputs.inRange p .zero))
    (old : Proof Δ (Identity.archive k p)) : Proof Δ (Color.Boards.archive s) :=
  Entries.build (.impIntro (Color.Boards.give
    (saved (PRA.under _ pages) (PRA.under _ pos) (PRA.under _ old) assumeEq)))

def nonempty (al : Proof Δ (aligned L p)) : Proof Δ (Inputs.inRange p .zero) :=
  replaceBound (Proof.conjLeft al).symmEq (.refl _)
    (extendBound (Grid.inside (Proof.conjRight al)) (withinNext (withinNext (withinSelf .one))))

def valid (al : Proof Δ (aligned L p)) (old : Proof Δ (Identity.state k p b)) :
    Proof Δ (Color.Boards.valid (snapshot k p b)) := by
  have pages : Proof Δ (.eq (fst (snapshot k p b)) (archive k p)) := pairFields.left _ _
  have pos := nonempty al
  exact .conjIntro (board pages pos (pairFields.right _ _) (.conjLeft old))
    (archived pages pos (.conjRight old))

def checked (M j : Term n) (hx : Proof Δ (inBoard k b x)) (al : Proof Δ (aligned L p))
    (old : Proof Δ (Identity.state k p b)) :
    Proof Δ (Color.Checked.state (snapshot k (pagesAt k M p b x j) (boardAt k M p b x j))) :=
  .conjIntro (valid (Prefix.matchesAt M j hx al) (Prefix.Check.afterDraw M j hx old))
    (Color.Checked.build (fun {_} =>
      Prefix.Check.diagonal (archive k (pagesAt k M p b x j)) M p j (PRA.under _ hx)))

end Projection
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
