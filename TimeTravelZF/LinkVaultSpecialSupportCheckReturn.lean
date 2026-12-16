import TimeTravelZF.LinkVaultSpecialSupportCheckBirth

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
def earlier (s w : Term n) := atKey (fst s) (Exit.key w)

structure Returned (Δ : List (Formula n)) (N s t b : Term n) where
  dots : Evidence Δ N (Mixed.boardFor s t) (rep (Annotation.frame t)) (Exit.key (Annotation.frame t))
    b (earlier s (Annotation.frame t))
  budget : Proof Δ (Internal.lower (funds (earlier s (Annotation.frame t))) (.numeral 2))
  graph : Proof Δ (.imp (.eq b .one)
    (extra N (rep (Annotation.frame t)) (Exit.key (Annotation.frame t))
      (chosen (Annotation.frame t)) (earlier s (Annotation.frame t))))

def returned (ok : Proof Δ (demandAt N (fst s) (Annotation.page t) (Annotation.frame t) b)) :
    Returned Δ N s t b :=
  ⟨Support.resume (.conjLeft ok),.conjLeft (.conjRight ok),.conjRight (.conjRight ok)⟩

def readLeft (old : Proof Δ (valid N s log)) (hit : Proof Δ (pointsTo log k f t r))
    (addr : Proof Δ (.eq (Annotation.left t) .zero))
    (kind : Proof Δ (.eq (which (Annotation.frame t)) (.numeral 3))) :
    Returned Δ N s t .zero :=
  returned (.impElim (.conjLeft (.impElim (fetch old hit) addr)) kind)

def readRight (old : Proof Δ (valid N s log)) (hit : Proof Δ (pointsTo log k f t r))
    (addr : Proof Δ (.eq (Annotation.left t) .zero))
    (kind : Proof Δ (.eq (which (Annotation.frame t)) (.numeral 4))) :
    Returned Δ N s t .zero :=
  returned (.impElim (.conjLeft (.conjRight (.impElim (fetch old hit) addr))) kind)

def readCollection (old : Proof Δ (valid N s log)) (hit : Proof Δ (pointsTo log k f t r))
    (addr : Proof Δ (.eq (Annotation.left t) .zero))
    (kind : Proof Δ (.eq (which (Annotation.frame t)) (.numeral 5))) :
    Returned Δ N s t .one :=
  returned (.impElim (.conjRight (.conjRight (.impElim (fetch old hit) addr))) kind)

def Returned.edge (ok : Returned Δ N s t .one) :
    let w := Annotation.frame t
    Proof Δ (mem (pageBelow (earlier s w)) (pair (chosen w) (.unary .pred (rep w)))) :=
  .conjRight (.conjRight (.impElim ok.graph (.refl .one)))

def Returned.prior (ok : Returned Δ N s t .one) :
    let w := Annotation.frame t
    Proof Δ (priorDot N (rep w) (Exit.key w) (earlier s w)) :=
  .conjLeft (.impElim ok.graph (.refl .one))

def Returned.bound (ok : Returned Δ N s t .one) :
    let w := Annotation.frame t
    Proof Δ (Internal.lower (.unary .pred (rep w)) (inc (chosen w))) :=
  .conjLeft (.conjRight (.impElim ok.graph (.refl .one)))
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
