import TimeTravelZF.LinkVaultDynamicProjectBinder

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
variable (H : Frame Δ op f r s g t k u v)
include H
def Frame.from10 (hi : Proof Δ (Internal.lower (hd f) (.numeral 10))) :
    Proof Δ (same f s g t u v) := by
  refine casesOf (P := Internal.lower (.numeral 10) (hd f)) (Q := upper (.numeral 10) (hd f))
    (Internal.compare _ _) ?_ ?_
  · exact (H.weaken _).object (PairRange.antisymm (PRA.under _ hi) assumeEq)
  · exact (H.weaken _).number (PairRange.strictBound assumeEq)

def Frame.from9 (hi : Proof Δ (Internal.lower (hd f) (.numeral 9))) :
    Proof Δ (same f s g t u v) := by
  refine casesOf (P := Internal.lower (.numeral 9) (hd f)) (Q := upper (.numeral 9) (hd f))
    (Internal.compare _ _) ?_ ?_
  · exact (H.weaken _).both (PairRange.antisymm (PRA.under _ hi) assumeEq)
  · exact (H.weaken _).from10 (PairRange.strictBound assumeEq)

def Frame.from8 (hi : Proof Δ (Internal.lower (hd f) (.numeral 8))) :
    Proof Δ (same f s g t u v) := by
  refine casesOf (P := Internal.lower (.numeral 8) (hd f)) (Q := upper (.numeral 8) (hd f))
    (Internal.compare _ _) ?_ ?_
  · exact (H.weaken _).negative (PairRange.antisymm (PRA.under _ hi) assumeEq)
  · exact (H.weaken _).from9 (PairRange.strictBound assumeEq)

def Frame.from7 (hi : Proof Δ (Internal.lower (hd f) (.numeral 7))) :
    Proof Δ (same f s g t u v) := by
  refine casesOf (P := Internal.lower (.numeral 7) (hd f)) (Q := upper (.numeral 7) (hd f))
    (Internal.compare _ _) ?_ ?_
  · have tag := PairRange.antisymm (PRA.under (Internal.lower (.numeral 7) (hd f)) hi) assumeEq
    exact (H.weaken _).fixed (reveal (j := 6) tag) (Rename.Target.atLt op _ r k)
  · exact (H.weaken _).from8 (PairRange.strictBound assumeEq)

def Frame.from6 (hi : Proof Δ (Internal.lower (hd f) (.numeral 6))) :
    Proof Δ (same f s g t u v) := by
  refine casesOf (P := Internal.lower (.numeral 6) (hd f)) (Q := upper (.numeral 6) (hd f))
    (Internal.compare _ _) ?_ ?_
  · have tag := PairRange.antisymm (PRA.under (Internal.lower (.numeral 6) (hd f)) hi) assumeEq
    exact (H.weaken _).fixed (reveal (j := 5) tag) (Rename.Target.atNumEq op _ r k)
  · exact (H.weaken _).from7 (PairRange.strictBound assumeEq)

def Frame.from5 (hi : Proof Δ (Internal.lower (hd f) (.numeral 5))) :
    Proof Δ (same f s g t u v) := by
  refine casesOf (P := Internal.lower (.numeral 5) (hd f)) (Q := upper (.numeral 5) (hd f))
    (Internal.compare _ _) ?_ ?_
  · exact (H.weaken _).row (PairRange.antisymm (PRA.under _ hi) assumeEq)
  · exact (H.weaken _).from6 (PairRange.strictBound assumeEq)

def Frame.agree :
    Proof Δ (same f s g t u v) := by
  refine casesOf (P := Internal.lower (.numeral 4) (hd f)) (Q := upper (.numeral 4) (hd f))
    (Internal.compare _ _) ?_ ?_
  · exact (H.weaken _).small assumeEq
  · exact (H.weaken _).from5 (PairRange.strictBound assumeEq)
end Project
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
