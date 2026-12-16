import TimeTravelZF.CheckEncode

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

namespace Annotation
variable {driver : Program 4}

def token (N s g pc w xs l : Term n) :=
  let q := Exit.start N s g
  let m := Birth.count q
  encode m (.unary .succ m) m (Birth.fresh N q) (Birth.mark N q) (Exit.page N s g)
    (Birth.fresh N q) pc l w xs

def insertCut (old : Funding.Ready Δ driver p i g s (cutCell f ctx l r) pc w xs)
    (prev : let N := (source driver).budget p
            Proof Δ (aligned test (world N p (Exit.dst N s g)) ctx xs a)) :
    let N := (source driver).budget p
    Proof Δ (aligned test (world N p (Exit.dst N s g)) (push (neg f) ctx)
      (Exit.saved N s g (Exit.branch pc w) xs) (push (token N s g pc w xs l) a)) :=
  extend prev (accept (construct w xs (Denials.issue old)))

end Annotation

end TreeScan.Travel.Inputs

end TimeTravelZF.Aux.Replay.Numeric.Internal
