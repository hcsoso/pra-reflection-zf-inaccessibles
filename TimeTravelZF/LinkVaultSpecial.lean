import TimeTravelZF.LinkVaultDynamicCases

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
/-- A checked proof address is nonzero. Zero represents the machine's
special return, whose saved frame already includes the entry kind. -/
def dest (l pc frame : Term n) := Term.ternary .ifZero l frame (Exit.branch pc frame)
def control (l pc w xs : Term n) := pair (.ternary .ifZero l .zero (push l pc)) (pair w xs)

def checked {q : Program 3} (ok : Proof Δ (provesAt q l ctx)) :
    Proof Δ (nonzeroTerm l) := TreeScan.liveOf (Proof.conjRight (TreeScan.recover ok))

def destZero (pc frame : Term n) : Proof Δ (.eq (dest .zero pc frame) frame) :=
  zeroBranch _ _

def destLive (pc frame : Term n) (live : Proof Δ (nonzeroTerm l)) :
    Proof Δ (.eq (dest l pc frame) (Exit.branch pc frame)) :=
  (mapThree .ifZero (Proof.impElim (zeroCases _) live) (.refl _) (.refl _)).eqTrans
    (succBranch _ _ _)

def controlZero (pc w xs : Term n) :
    Proof Δ (.eq (control .zero pc w xs) (pair .zero (pair w xs))) :=
  mapTwo .pairCode (zeroBranch _ _) (.refl _)

def controlLive (pc w xs : Term n) (live : Proof Δ (nonzeroTerm l)) :
    Proof Δ (.eq (control l pc w xs) (Reindex.child l pc w xs)) :=
  mapTwo .pairCode ((mapThree .ifZero (Proof.impElim (zeroCases _) live) (.refl _) (.refl _)).eqTrans
    (succBranch _ _ _)) (.refl _)

def numbers (l pc frame : Term n) : Proof Δ (.eq (Env.nums (dest l pc frame)) (Env.nums frame)) := by
  refine casesOf (P := .eq l .zero) (Q := nonzeroTerm l) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · have eq : Proof (.eq l .zero :: Δ) (.eq (dest l pc frame) frame) :=
      (mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans (zeroBranch _ _)
    exact mapOne .rightCode (mapOne bindings eq)
  · have eq := destLive (Δ := nonzeroTerm l :: Δ) pc frame (branchAssumption _)
    exact (mapOne .rightCode (mapOne bindings eq)).eqTrans (Frozen.branchNumbers _ _)
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
