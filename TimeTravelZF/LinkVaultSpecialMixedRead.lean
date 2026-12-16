import TimeTravelZF.LinkVaultSpecialMixed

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
namespace Mixed
variable {gate : Program 1} {zs shelf : Term n}
def extract (ok : Proof Δ (.eq (.ternary .ifZero (fst w) .zero (.unary gate x)) .one)) :
    Proof Δ (guarded gate w x) := by
  have h : Proof Δ (nonzeroTerm (fst w)) := by
    refine .impIntro (.impElim (.succNotZero .zero) ?_)
    exact (PRA.under _ ok.symmEq).eqTrans (selectZero _ _ assumeEq)
  exact .conjIntro h ((selectLive _ _ h).symmEq.eqTrans ok)

def destination (gate : Program 1) (t r : Term n) :=
  Formula.conj
    (.imp (.eq (Annotation.left t) .zero)
      (guarded gate (Annotation.frame t) (Links.target t r)))
    (.imp (nonzeroTerm (Annotation.left t))
      (provesAt Library.rule (Annotation.left t) (push (sourceF r) (context r))))

def fetch (old : Proof Δ (sites gate log)) (hit : Proof Δ (pointsTo log k f t r)) :
    Proof Δ (destination gate t r) := by
  have read := Entries.get old (Proof.conjLeft (Proof.conjRight hit))
  have h := (checkEq gate (Links.number r) (sourceF r) (origin t) (Annotation.pivot t)
    (counter t) (Annotation.left t) (Annotation.frame t) (Annotation.page t)
    (context r) (Annotation.deps t) (notes r) (children r)).symmEq.eqTrans read
  refine .conjIntro (.impIntro (extract ?_)) (.impIntro ?_)
  · exact (selectZero _ _ assumeEq).symmEq.eqTrans (PRA.under _ h)
  · exact (selectLive _ _ (branchAssumption _)).symmEq.eqTrans (PRA.under _ h)

def storeProof (N s g pc w xs a refs : Term n) (old : Proof Δ (sites gate log))
    (ok : Proof Δ (provesAt Library.rule l (push f ctx))) :
    Proof Δ (sites gate (Links.add N s g f ctx pc w xs l a refs log)) :=
  Entries.append old (acceptProof _ _ _ _ _ _ _ _ _ _ ok)

def insert (log f j v pc w u ctx xs a refs : Term n) :=
  snoc log (item (size log) f j v pc .zero w u ctx xs a refs)

def storeSpecial (old : Proof Δ (sites gate log))
    (ok : Proof Δ (guarded gate w (item (size log) f j v pc .zero w u ctx xs a refs))) :
    Proof Δ (sites gate (insert log f j v pc w u ctx xs a refs)) :=
  Entries.append old (acceptSpecial ok)

def readMoved (b u : Term n) (ok : Proof Δ (sites gate log))
    (hit : Proof Δ (pointsTo log k f t r)) :
    Proof Δ (destination gate (moved b u t) r) := by
  have e := movedEq (Δ := Δ) b u t r
  exact fetch ok (.conjIntro (.conjLeft hit) (.conjIntro
    ((Proof.conjLeft (Proof.conjRight hit)).eqTrans (mapOne .succ e.symmEq))
    (.conjRight (.conjRight hit))))
end Mixed
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
