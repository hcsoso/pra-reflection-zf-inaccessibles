import TimeTravelZF.LinkVaultReturn

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
variable {key other : Term n}

def carryNegative (call : Proof Δ (Denials.usable N p s y z j a d u v key other l))
    (arg : Proof Δ (row Annotation.test (world N p s) (neg h) x t))
    (bound : Proof Δ (Internal.lower (Denials.rank other) (Denials.rank (neg h)))) :
    Proof Δ (row Annotation.test (world N p (result s a d u v j z))
      (neg h) (.binary sendCode x (.unary .succ j)) (moved a u t)) := by
  have payload := Annotation.extract arg
  have next := Denials.transfer (Proof.conjRight payload) call
    (extendBound bound (Denials.direct h))
  have data := (mapTwo sendCode (Proof.conjLeft payload) (.refl (.unary .succ j))).eqTrans
    (Denials.send (Exit.branch (counter t) (Annotation.frame t)) (Annotation.deps t) call)
  exact Inputs.change (.refl _) data.symmEq (.refl _)
    (Annotation.accept (Annotation.construct (Annotation.frame t) (Annotation.deps t) next))

def carryAnnotation (call : Proof Δ (Denials.usable N p s y z j a d u v key other l))
    (arg : Proof Δ (row Annotation.test (world N p s) f x t))
    (bound : Proof Δ (Internal.lower (Denials.rank other) (Denials.rank f))) :
    Proof Δ (row Annotation.test (world N p (result s a d u v j z))
      f (.binary sendCode x (.unary .succ j)) (moved a u t)) := by
  let P := Formula.eq f (neg (tl f))
  refine Orient.split P ?_ (Archive.other _ _ _ (.logical (.premise .zero)))
  have e : Proof (P :: Δ) P := assumeEq
  exact Inputs.change e.symmEq (.refl _) (.refl _)
    (carryNegative (PRA.under _ call) (Inputs.change e (.refl _) (.refl _) (PRA.under _ arg))
      (replaceBound (.refl _) (mapOne gradeCode e) (PRA.under _ bound)))

def sent (j x : Term n) := Term.binary sendCode x (.unary .succ j)
def sentLeaf (a u j h x c : Term n) :=
  node (header h (sent j x) (moved a u (note c)) (pointer c)) .zero .zero

def carryLeaf (call : Proof Δ (Denials.usable N p s y z j a d u v key other l))
    (old : Proof Δ (valid (world N p s) (pair log k) f x c))
    (bound : Proof Δ (Internal.lower (Denials.rank other) (Denials.rank f)))
    (same : Proof Δ (compatible f h)) (ne : Proof Δ (Formula.eq (hd h) (.numeral 9)).neg) :
    Proof Δ (valid (world N p (result s a d u v j z)) (pair log k) h (sent j x)
      (sentLeaf a u j h x c)) := by
  have rows := read old
  have ann := carryAnnotation call (Proof.conjLeft rows) bound
  exact leaf (Archive.retarget (weak same) ann)
    (Links.carry a u same (.conjLeft (.conjRight rows))) ne

def componentBounds (f h : Term n) :
    let g := Denials.rank (tagTerm 9 (pair f h))
    Proof Δ (.conj (Internal.lower g (Denials.rank f)) (Internal.lower g (Denials.rank h))) := by
  have bounds := maxBounds (Δ := Δ) (Denials.rank f) (Denials.rank h)
  have e := (Denials.pairRank (Δ := Δ) f h).symmEq
  exact .conjIntro (replaceBound e (.refl _) (.conjLeft bounds))
    (replaceBound e (.refl _) (.conjRight bounds))
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
