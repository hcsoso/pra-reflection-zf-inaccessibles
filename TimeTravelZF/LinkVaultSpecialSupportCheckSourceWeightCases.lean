import TimeTravelZF.LinkVaultSpecialSupportCheckSourceWeight

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Special
variable {frame deps kind key : Term n}
namespace Support
open Birth
namespace Check
namespace Origin
variable {labels shelf zs : Term n}
namespace Weight
open ZF.Bisimulation
variable {op : Program 2}

def congr (e : Proof Δ (.eq f h)) : Proof Δ (.eq (weight f) (weight h)) :=
  mapOne gradeCode (mapOne TriggerKeys.embedCode e)

def atomic (j : Nat) (lt : j < 2) (x y : Term n) :
    Proof Δ (.eq (weight (joinCode j x y)) .zero) := by
  have low : Proof Δ (Internal.lower (.numeral 7) (.numeral j)) := by
    have e := numeralSum (Δ := Δ) j (7-j)
    rw [show j + (7-j) = 7 by omega] at e
    exact fitOfGap e
  have hi := replaceBound (.refl _) (headEq (.numeral j) (pair x y)).symmEq low
  exact (mapOne gradeCode (Rename.embedAtom j lt x y)).eqTrans (.conjRight (Signature.atom hi))

def atom (op : Program 2) (j : Nat) (lt : j < 2) (x y r k : Term n) :
    Proof Δ (sameGrade op (joinCode j x y) r k) :=
  (atomic j lt x y).eqTrans ((congr (Rename.atAtom op j lt x y r k)).eqTrans
    (atomic j lt _ _)).symmEq

def negEq (f : Term n) : Proof Δ (.eq (weight (negCode f)) (inc (weight f))) :=
  (mapOne gradeCode (embedNeg f)).eqTrans (Denials.negRank _)

def joinEq (a b : Term n) : Proof Δ (.eq (weight (sourceJoin a b)) (larger (weight a) (weight b))) :=
  (mapOne gradeCode (embedJoin _ _)).eqTrans (Denials.pairRank _ _)

def exEq (f : Term n) : Proof Δ (.eq (weight (existsCode f)) (weight f)) :=
  (mapOne gradeCode (embedExists _)).eqTrans (Denials.binderRank 0 _)

def negative (ih : Proof Δ (below op k (pair (negCode a) r)))
    (fit : Proof Δ (Internal.lower r (negCode a))) (sc : Proof Δ (fitsAt d (negCode a))) :
    Proof Δ (sameGrade op (negCode a) r k) := by
  have lt := bodySmaller (Δ := Δ) (.numeral 2) a
  have child := earlier ih (sameLevel fit lt) (withinPrev (extendBound fit lt))
    (liveEq (negScope d a) sc)
  exact (negEq a).eqTrans ((mapOne .succ child).eqTrans
    ((congr (Rename.atNeg op a r k fit)).eqTrans (negEq _)).symmEq)

def joined (ih : Proof Δ (below op k (pair (sourceJoin a b) r)))
    (fit : Proof Δ (Internal.lower r (sourceJoin a b))) (sc : Proof Δ (fitsAt d (sourceJoin a b))) :
    Proof Δ (sameGrade op (sourceJoin a b) r k) := by
  have l := leftSmaller (Δ := Δ) (.numeral 3) a b
  have h := rightSmaller (Δ := Δ) (.numeral 3) a b
  have args := joinScope sc
  have A := earlier ih (sameLevel fit l) (withinPrev (extendBound fit l)) (.conjLeft args)
  have B := earlier ih (sameLevel fit h) (withinPrev (extendBound fit h)) (.conjRight args)
  exact (joinEq a b).eqTrans ((mapThree .ifZero (mapTwo .sub B A) A B).eqTrans
    ((congr (Rename.atJoin op a b r k fit)).eqTrans (joinEq _ _)).symmEq)

def quantified (ih : Proof Δ (below op k (pair (existsCode a) r)))
    (fit : Proof Δ (Internal.lower r (existsCode a))) (sc : Proof Δ (fitsAt d (existsCode a))) :
    Proof Δ (sameGrade op (existsCode a) r k) := by
  have lt := bodySmaller (Δ := Δ) (.numeral 4) a
  have child := earlier ih (underBinder fit lt) (prevAllowance (extendBound fit lt)) (existsScope sc)
  exact (exEq a).eqTrans (Proof.eqTrans child
    ((congr (Rename.atExists op a r k fit)).eqTrans (exEq _)).symmEq)
end Weight
end Origin
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
