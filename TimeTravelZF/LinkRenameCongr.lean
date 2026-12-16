import TimeTravelZF.LinkRenameShape

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Signature
variable {op : Program 2}
def reconstruct (tag : Proof Δ (.eq (hd f) (hd h)))
    (body : Proof Δ (.eq (tl (shape f)) (tl (shape h)))) :
    Proof Δ (.eq (shape f) (shape h)) := by
  have parts := (tailEq _ _).symmEq.eqTrans
    ((mapOne .rightCode (mapOne .pred (openShape f).symmEq)).eqTrans
      (body.eqTrans ((mapOne .rightCode (mapOne .pred (openShape h))).eqTrans (tailEq _ _))))
  exact (openShape _).eqTrans ((mapTwo .nodeCode tag parts).eqTrans (openShape _).symmEq)

def negate (ok : Proof Δ (compatible a b)) : Proof Δ (compatible (neg a) (neg b)) :=
  .conjIntro (reconstruct ((headEq _ _).eqTrans (headEq _ _).symmEq)
    ((negShape _).eqTrans ((Proof.conjLeft ok).eqTrans (negShape _).symmEq)))
    ((Denials.negRank _).eqTrans ((mapOne .succ (Proof.conjRight ok)).eqTrans (Denials.negRank _).symmEq))

def both (l : Proof Δ (compatible a b)) (r : Proof Δ (compatible x y)) :
    Proof Δ (compatible (Cert.joinF a x) (Cert.joinF b y)) := by
  have A := Proof.conjRight l
  have B := Proof.conjRight r
  have eq := mapTwo .pairCode (mapTwo .pairCode (Proof.conjLeft l) A)
    (mapTwo .pairCode (Proof.conjLeft r) B)
  exact .conjIntro (reconstruct ((headEq _ _).eqTrans (headEq _ _).symmEq)
    ((Cert.pairShape _ _).eqTrans (eq.eqTrans (Cert.pairShape _ _).symmEq)))
    ((Denials.pairRank _ _).eqTrans ((mapThree .ifZero (mapTwo .sub B A) A B).eqTrans
      (Denials.pairRank _ _).symmEq))

def bind (hi : Proof Δ (Internal.lower t (.numeral 10))) (ok : Proof Δ (compatible a b)) :
    Proof Δ (compatible (push t a) (push t b)) := by
  have l := binder a hi
  have r := binder b hi
  exact .conjIntro ((Proof.conjLeft l).eqTrans ((mapTwo .nodeCode (.refl t) (Proof.conjLeft ok)).eqTrans
      (Proof.conjLeft r).symmEq))
    ((Proof.conjRight l).eqTrans ((Proof.conjRight ok).eqTrans (Proof.conjRight r).symmEq))

def renamedAtom (op : Program 2) (r k : Term n) (lo : Proof Δ (Internal.lower (.numeral 7) (hd f))) :
    Proof Δ (compatible f (Rename.Target.entry op f r k)) := by
  let ys := Rename.Target.args op f r k
  have tag := firstEq (Rename.Target.code (Δ := Δ) op f r k)
  have eq := courseEquation (Δ := Δ) (Rename.Target.step op) (Rename.key f r) k
  unfold Rename.Target.step at eq
  have top := (mapOne .leftCode (mapOne .pred (eq.eqTrans
    (binaryComp .nodeCode _ _ ys tag (.refl _))))).eqTrans (headEq _ _)
  have left := atom lo
  have right := atom (replaceBound (.refl _) top.symmEq lo)
  exact .conjIntro ((Proof.conjLeft left).eqTrans ((mapTwo .nodeCode top.symmEq (.refl _)).eqTrans
    (Proof.conjLeft right).symmEq)) ((Proof.conjRight left).eqTrans (Proof.conjRight right).symmEq)
end Signature

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
