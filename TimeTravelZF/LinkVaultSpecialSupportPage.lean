import TimeTravelZF.LinkVaultSpecialSupport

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
def inc (v : Term n) := Term.unary .succ v
def point (N v k b : Term n) := Travel.dot b k N (Grid.indices v)
def pastAt (N s t : Term n) := snd (roof N (born N s t))
def finishAt (N s t : Term n) := two N (born N s t)

structure Evidence (Δ : List (Formula n)) (N state v k b past : Term n) where
  archived : Proof Δ (Travel.slot (fst state) (inc (inc k)) past)
  width : Proof Δ (.eq (Travel.width past) (inc (inc v)))
  before : Proof Δ (Travel.slot (fst past) v (point N v k b))
  first : Proof Δ (Travel.slot (fst past) (inc v) (point N (inc v) (inc k) .one))
  now : Proof Δ (Travel.slot (dots state) v (point N v k b))
  key : Proof Δ (Travel.slot (dots state) (inc v) (point N (inc v) (inc k) .one))
  mark : Proof Δ (Travel.slot (dots state) (inc (inc v)) (point N (inc (inc v)) (inc (inc k)) .one))

def At.birthSlot (h : At Δ s v k) (N : Term n) (e : Proof Δ (.eq (flag t) b)) :
    Proof Δ (Travel.slot (dots (born N s t)) v (point N v k b)) := by
  have eq := mapTwo .pairCode e (mapTwo .pairCode h.time
    (mapTwo .pairCode (.refl N) (mapOne Lists.indices h.pos)))
  exact (mapTwo Lists.lookup (.refl _) h.pos.symmEq).eqTrans
    ((newSlot _ _ _).eqTrans (mapOne .succ eq))

def At.triple (h : At Δ s v k) (N : Term n) (e : Proof Δ (.eq (flag t) b)) :
    Evidence Δ N (finishAt N s t) v k b (pastAt N s t) := by
  have a := h.step N t
  have d := a.step N .zero
  have first := a.birthSlot (t := .zero) N (zeroBranch _ _)
  have prev := Birth.oldSlot N .zero (h.birthSlot N e)
  have saved := (mapTwo Lists.lookup (Birth.archive N (roof N (born N s t)) .zero)
    d.time.symmEq).eqTrans (Birth.last _ _)
  exact ⟨saved,d.pos,prev,first,Birth.oldSlot N .zero prev,Birth.oldSlot N .zero first,
    d.birthSlot (t := .zero) N (zeroBranch _ _)⟩

def Evidence.change (h : Evidence Δ N s v k b past) (e : Proof Δ (.eq u s)) :
    Evidence Δ N u v k b past := by
  have ds := mapOne .leftCode (mapOne .rightCode e)
  exact ⟨(mapTwo Lists.lookup (mapOne .leftCode e) (.refl _)).eqTrans h.archived,
    h.width,h.before,h.first,(mapTwo Lists.lookup ds (.refl _)).eqTrans h.now,
    (mapTwo Lists.lookup ds (.refl _)).eqTrans h.key,
    (mapTwo Lists.lookup ds (.refl _)).eqTrans h.mark⟩

def Evidence.draw (h : Evidence Δ N s v k b past) (x l : Term n) :
    Evidence Δ N (output N s x l) v k b past :=
  ⟨outputPage N x l h.archived,h.width,h.before,h.first,outputSlot N x l h.now,
    outputSlot N x l h.key,outputSlot N x l h.mark⟩
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
