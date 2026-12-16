import TimeTravelZF.LinkVaultSpecialFrame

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
def active (l pc w xs : Term n) :=
  pair (.ternary .ifZero (fst w) (push l pc) .zero) (pair w xs)

def ordinaryControl (l pc xs : Term n) (h : Proof Δ (.eq (fst w) .zero)) :
    Proof Δ (.eq (active l pc w xs) (Reindex.child l pc w xs)) :=
  mapTwo .pairCode ((mapThree .ifZero h (.refl _) (.refl _)).eqTrans (zeroBranch _ _)) (.refl _)

def specialControl (l pc xs : Term n) (h : Proof Δ (nonzeroTerm (fst w))) :
    Proof Δ (.eq (active l pc w xs) (pair .zero (pair w xs))) :=
  mapTwo .pairCode ((mapThree .ifZero (Proof.impElim (zeroCases _) h) (.refl _) (.refl _)).eqTrans
    (succBranch _ _ _)) (.refl _)

def ordinaryTarget (frame : Term n) (row : Proof Δ (Travel.slot p pc l)) :
    Proof Δ (.eq (Exit.target p (Exit.branch pc frame))
      (.ternary .ifZero (fst (Exit.branch pc frame)) (push l (.unary .succ pc)) .zero)) :=
  (Exit.branchTarget frame row).eqTrans ((mapThree .ifZero (ordinaryKind pc frame)
    (.refl _) (.refl _)).eqTrans (zeroBranch _ _)).symmEq

def specialTarget (l pc p : Term n) (h : Proof Δ (nonzeroTerm (fst frame))) :
    Proof Δ (.eq (Exit.target p frame)
      (.ternary .ifZero (fst frame) (push l pc) .zero)) :=
  (Exit.special p h).eqTrans ((mapThree .ifZero (Proof.impElim (zeroCases _) h)
    (.refl _) (.refl _)).eqTrans (succBranch _ _ _)).symmEq

/-- Routing alone does not certify the data in a special frame. -/
def routes (p l pc frame : Term n) :=
  Formula.conj (.imp (.eq l .zero) (nonzeroTerm (fst frame)))
    (.imp (nonzeroTerm l) (Travel.slot p pc l))

def target (ok : Proof Δ (routes p l pc frame)) :
    let w := dest l pc frame
    Proof Δ (.eq (Exit.target p w)
      (.ternary .ifZero (fst w) (push l (.unary .succ pc)) .zero)) := by
  refine casesOf (P := .eq l .zero) (Q := nonzeroTerm l) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · have h := Proof.impElim (PRA.under (.eq l .zero) (Proof.conjLeft ok)) assumeEq
    have e : Proof (.eq l .zero :: Δ) (.eq (dest l pc frame) frame) :=
      (mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans (zeroBranch _ _)
    exact specialTarget _ _ _ (liveEq (mapOne .leftCode e.symmEq) h)
  · have live := branchAssumption (Δ := Δ) (nonzeroTerm l)
    have row := Proof.impElim (PRA.under _ (Proof.conjRight ok)) live
    have e := destLive pc frame live
    have tag := mapOne .leftCode e
    have idx := mapOne .leftCode (mapOne .rightCode e)
    have address := mapOne .pred (mapTwo Lists.lookup (.refl p) idx)
    have destEq := mapThree .ifZero tag (mapTwo .nodeCode address (mapOne .succ idx)) (.refl .zero)
    exact destEq.eqTrans ((ordinaryTarget frame row).eqTrans
      (mapThree .ifZero tag.symmEq (.refl _) (.refl _)))

def returned (deps arg j : Term n) (ok : Proof Δ (routes p l pc frame)) :
    let w := dest l pc frame
    Proof Δ (.eq (Exit.next p w deps arg j) (active l (.unary .succ pc) w (shifted arg j deps))) :=
  mapTwo .pairCode (target ok) (.refl _)

def specialRoute (p pc : Term n) (h : Proof Δ (nonzeroTerm (fst frame))) :
    Proof Δ (routes p .zero pc frame) :=
  .conjIntro (.impIntro (PRA.under _ h))
    (.impIntro (.absurd (.impElim (branchAssumption _) (.refl _))))

def proofRoute {q : Program 3} (ok : Proof Δ (provesAt q l ctx))
    (row : Proof Δ (Travel.slot p pc l)) (frame : Term n) :
    Proof Δ (routes p l pc frame) :=
  .conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (checked ok)) assumeEq)))
    (.impIntro (PRA.under _ row))
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
