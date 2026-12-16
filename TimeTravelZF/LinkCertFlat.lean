import TimeTravelZF.LinkCertShape

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
def flat (f : Term n) :=
  Formula.conj (.eq (hd f) (.numeral 9))
    (.conj (Formula.eq (hd (fst (tl f))) (.numeral 9)).neg
      (Formula.eq (hd (snd (tl f))) (.numeral 9)).neg)

def nonPair (same : Proof Δ (compatible f h))
    (ne : Proof Δ (Formula.eq (hd f) (.numeral 9)).neg) :
    Proof Δ (Formula.eq (hd h) (.numeral 9)).neg :=
  .impIntro (.impElim (PRA.under _ ne)
    ((PRA.under _ (Proof.conjLeft (weak same))).eqTrans assumeEq))

def transferred (a u j h x c : Term n) :=
  leafPair a u j (fst (tl h)) (snd (tl h)) x c

def flatCarry (call : Proof Δ (Denials.usable N p s y z j a d u v pc f l))
    (old : Proof Δ (valid (world N p s) (pair log k) f x c))
    (same : Proof Δ (compatible f h)) (form : Proof Δ (flat f)) :
    Proof Δ (valid (world N p (result s a d u v j z)) (pair log k) h
      (sent j x) (transferred a u j h x c)) := by
  have left := exposePair (Proof.conjLeft form)
  have right := exposePair ((Proof.conjLeft (weak same)).symmEq.eqTrans (.conjLeft form))
  have parts := ordered (Links.join (formulaEq left.symmEq) (Links.join same (formulaEq right)))
  have bound := replaceBound (.refl _) (mapOne gradeCode left) (withinSelf _)
  have L := Proof.conjLeft parts
  have R := Proof.conjRight parts
  exact relabel right.symmEq (.refl _) (carryPair call (relabel left (.refl _) old) bound L R
    (nonPair L (.conjLeft (.conjRight form))) (nonPair R (.conjRight (.conjRight form))))
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
