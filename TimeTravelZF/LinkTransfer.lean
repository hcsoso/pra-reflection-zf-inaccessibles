import TimeTravelZF.LinkFixed

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

def issue (N s g f ctx pc w xs l a refs log : Term n) :
    let next := add N s g f ctx pc w xs l a refs log
    Proof Δ (row test (pair next (size next)) (neg f) (token N s g pc w xs l)
      (ref (size log) f ctx a refs)) := by
  let r := ref (size log) f ctx a refs
  let item := History.item (size log) f (label N s g pc w l) (Exit.page N s g) ctx xs a refs
  have k : Proof Δ (.eq (number r) (size log)) := pairFields.left _ _
  have src : Proof Δ (.eq (sourceF r) f) :=
    (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
  have hit := (mapTwo Lists.lookup (.refl (snoc log item)) k).eqTrans (Birth.last log item)
  have targetEq := freshEq (Δ := Δ) N s g f ctx pc w xs l a refs log
  have lt := replaceBound (Birth.length log item).symmEq (mapOne .succ k.symmEq)
    (withinSelf (.unary .succ (size log)))
  exact encode (.impIntro (PRA.under _ (.conjIntro lt (.conjIntro
    (hit.eqTrans (mapOne .succ targetEq.symmEq))
    (formulaEq ((tailEq _ _).eqTrans src.symmEq))))))

def cut (N s g f pc w xs l : Term n) (old : Proof Δ (availableNow log ctx a refs)) :
    Proof Δ (availableNow (add N s g f ctx pc w xs l a refs log) (push (neg f) ctx)
      (push (token N s g pc w xs l) a) (push (ref (size log) f ctx a refs) refs)) :=
  extend (grow _ old) (issue N s g f ctx pc w xs l a refs log)

def carry (b u : Term n) (same : Proof Δ (compatible f orig))
    (old : Proof Δ (row test (pair log k) f t r)) :
    Proof Δ (row test (pair log k) orig (moved b u t) r) := by
  let P := Formula.eq (hd orig) (.numeral 8)
  refine encode (.impIntro ?_)
  have tag : Proof (P :: Δ) P := assumeEq
  have eq := PRA.under P same
  have src := Proof.impElim (PRA.under P (decode old)) ((Proof.conjLeft (weak eq)).eqTrans tag)
  have pe := peel eq tag
  have rev : Proof (P :: Δ) (compatible (tl orig) (tl f)) :=
    .conjIntro (Proof.conjLeft pe).symmEq (Proof.conjRight pe).symmEq
  exact .conjIntro (.conjLeft src) (.conjIntro
    ((Proof.conjLeft (Proof.conjRight src)).eqTrans (mapOne .succ (movedEq b u t r).symmEq))
    (join rev (.conjRight (.conjRight src))))

def resume (b u : Term n) (old : Proof Δ (availableNow log ctx a refs))
    (positive : Proof Δ (mem ctx f)) (same : Proof Δ (compatible f orig))
    (frozen : Proof Δ (availableNow log h ann kids)) :
    Proof Δ (availableNow log (push orig h) (push (moved b u (pick ctx a f)) ann)
      (push (pick ctx refs f) kids)) :=
  extend frozen (carry b u same (.conjRight (.conjRight (select old positive))))

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
