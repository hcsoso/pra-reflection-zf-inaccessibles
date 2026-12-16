import TimeTravelZF.LinkVaultDynamicProjectRoom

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
def Frame.child (l : Proof Δ (Internal.lower f (.unary .succ a)))
    (q : Proof Δ (Internal.lower g (.unary .succ (Rename.Target.entry op a r k)))) :
    Proof Δ (same a s (Rename.Target.entry op a r k) t u v) :=
  earlier H.ih (Compare.smaller (sameLevel H.fit l)
    (Compare.smaller (sameLevel H.L.fits l) (sameLevel H.B.fits q)))
    (pack (.refl _) (extendBound H.fit (extendBound l (withinNext (withinSelf _))))
      (H.L.below l) (H.B.below q) H.depth H.param)

def Frame.obj (l : Proof Δ (Internal.lower f (.unary .succ a)))
    (q : Proof Δ (Internal.lower g (.unary .succ (Rename.Target.entry op a (.unary .pred r) k)))) :
    Proof Δ (same a s (Rename.Target.entry op a (.unary .pred r) k) t u v) :=
  earlier H.ih (Compare.smaller (TreeScan.underBinder H.fit l)
    (Compare.smaller (sameLevel H.L.fits l) (sameLevel H.B.fits q)))
    (pack (.refl _) (prevAllowance (extendBound H.fit l)) (H.L.below l) (H.B.below q) H.depth H.param)

def Frame.num (l : Proof Δ (Internal.lower f (.unary .succ a)))
    (q : Proof Δ (Internal.lower g (.unary .succ (Rename.Target.entry op a r k)))) :
    Proof Δ (same a (.unary .pred s) (Rename.Target.entry op a r k) (.unary .pred t) u v) :=
  earlier H.ih (Compare.smaller (sameLevel H.fit l)
    (Compare.smaller (TreeScan.underBinder H.L.fits l) (TreeScan.underBinder H.B.fits q)))
    (pack (.refl _) (extendBound H.fit (extendBound l (withinNext (withinSelf _))))
      (H.L.bind l) (H.B.bind q) ((H.L.deeper l).eqTrans
        ((mapOne .succ H.depth).eqTrans (H.B.deeper q).symmEq)) H.param)
end Project
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
