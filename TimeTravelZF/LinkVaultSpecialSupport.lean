import TimeTravelZF.LinkVaultSpecialMixedBatch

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
def clock (s : Term n) := size (fst s)

structure At (Δ : List (Formula n)) (s v k : Term n) where
  pos : Proof Δ (.eq (count s) v)
  time : Proof Δ (.eq (clock s) k)

def At.step (h : At Δ s v k) (N t : Term n) :
    At Δ (born N s t) (.unary .succ v) (.unary .succ k) :=
  ⟨(countNext N s t).eqTrans (mapOne .succ h.pos),
    (mapOne Lists.size (Birth.archive N s t)).eqTrans
      ((Birth.length _ _).eqTrans (mapOne .succ h.time))⟩

def At.change (h : At Δ s v k) (e : Proof Δ (.eq u s)) : At Δ u v k :=
  ⟨(mapOne Lists.size (mapOne .leftCode (mapOne .rightCode e))).eqTrans h.pos,
    (mapOne Lists.size (mapOne .leftCode e)).eqTrans h.time⟩

def At.reindex (h : At Δ s v k) (p : Proof Δ (.eq v a)) (q : Proof Δ (.eq k b)) :
    At Δ s a b := ⟨h.pos.eqTrans p,h.time.eqTrans q⟩

def startPair (N s x l : Term n) := pair (Birth.prepared N s x l) x

def insertAt (N s x l : Term n) (m : Nat) :
    At Δ (ins N (startPair N s x l) (.numeral m))
      (plus (count s) (.numeral m)) (plus (clock s) (.numeral m)) := by
  induction m with
  | zero =>
    have h : At Δ (Birth.prepared N s x l) (count s) (clock s) :=
      ⟨mapOne Lists.size (prepareDots _ _ _ _),mapOne Lists.size (preparePages _ _ _ _)⟩
    exact (h.change (beginIns N s x l)).reindex (addZero _).symmEq (addZero _).symmEq
  | succ m ih =>
    exact ((ih.step N (baseAt N (startPair N s x l) (.numeral m))).change
      (insNext _ _ _)).reindex (addSucc _ _).symmEq (addSucc _ _).symmEq

def insStart (N s x : Term n) := ins N (startPair N s x (.numeral 2)) .one
def colStart (N s x : Term n) := loop N (mid N s x (.numeral 4)) .one

def colAt (N s x : Term n) :
    At Δ (colStart N s x) (plus (count s) (.numeral 5)) (plus (clock s) (.numeral 5)) := by
  have h := insertAt (Δ := Δ) N s x (.numeral 4) 4
  have a := h.change (loopZero N (mid N s x (.numeral 4)))
  exact ((a.step N .zero).change (loopNext _ _ .zero)).reindex
    (addSucc _ _).symmEq (addSucc _ _).symmEq
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
