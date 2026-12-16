import TimeTravelZF.LinkVaultDynamicProjectChild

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
namespace Dynamic
open Library.Partial.Walk
variable {src : Bool} {R : Formula n}
open Library.Partial
variable {ys zs : Fin 3 → Term n} {P Q : Program 3}
namespace Project
variable {op : Program 2}
def low (s u : Term n) (lo : Proof Δ (Internal.lower (.numeral 4) (hd f))) :
    Proof Δ (.eq (Walk.entry true f s u) (push (hd f) .zero)) := by
  let ts := Walk.inputs true f s u
  have tag := firstEq (Walk.original (Δ := Δ) true f s u)
  have pos := Proof.impElim (zeroCases _) (diffLive (incBound lo))
  refine (courseEquation (Walk.step true) _ u).eqTrans ?_
  unfold Walk.step
  exact binaryComp .nodeCode _ _ ts tag
    (takeSucc _ _ _ ts ((binaryComp .sub _ _ ts (numeralEquation ts 5) tag).eqTrans pos)
      (numeralEquation ts 0))

def rowValue (a b s u : Term n) :
    Proof Δ (.eq (Walk.entry true (joinCode 5 a b) s u) (tagTerm 5 (Walk.result true a s u))) :=
  Walk.rowEq true _ _ _ ((unaryComp .leftCode _ _ (Walk.data true 5 (pair a b) s u)).eqTrans
    (pairFields.left _ _))

def splitPair {j : Nat} (tag : Proof Δ (.eq (hd f) (.numeral (j+1)))) :
    Proof Δ (.eq f (joinCode (j+1) (lhs f) (rhs f))) :=
  (reveal tag).eqTrans (mapTwo .nodeCode (.refl _) (PairRange.allPairs _).symmEq)

variable (H : Frame Δ op f r s g t k u v)
include H
def Frame.small (lo : Proof Δ (Internal.lower (.numeral 4) (hd f))) :
    Proof Δ (same f s g t u v) := by
  have seven := extendBound (fitOfGap (numeralSum 4 3)) lo
  have e := Proof.conjLeft (Links.weak (Signature.renamedAtom op r k seven))
  have tag := e.eqTrans (mapOne .leftCode (mapOne .pred H.eq))
  exact (low s u lo).eqTrans ((mapTwo .nodeCode tag (.refl _)).eqTrans
    (low t v (replaceBound (.refl _) tag lo)).symmEq)

def Frame.row (tag : Proof Δ (.eq (hd f) (.numeral 5))) :
    Proof Δ (same f s g t u v) := by
  refine H.move (splitPair (j := 4) tag) (Rename.Target.atRow op _ _ r k) fun J => ?_
  exact (rowValue _ _ _ _).eqTrans ((mapTwo .nodeCode (.refl _)
    (mapTwo (Walk.op true) (.refl _) (mapTwo .pairCode J.depth J.param))).eqTrans
      (rowValue _ _ _ _).symmEq)

def Frame.fixed (e : Proof Δ (.eq f a)) (d : Proof Δ (.eq (Rename.Target.entry op a r k) a)) :
    Proof Δ (same f s g t u v) :=
  H.move e d fun J => independent true J.L J.B J.depth J.param
end Project
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
