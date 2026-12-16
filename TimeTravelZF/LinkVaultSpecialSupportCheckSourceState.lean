import TimeTravelZF.LinkVaultSpecialSupportCheckSourceTrace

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
namespace Origin
variable {labels shelf zs : Term n}
structure State (Δ : List (Formula n)) (N p s book log vault shelf labels : Term n) where
  archive : ArchiveState Δ Scope.gate N p s book log vault shelf
  trace : Trace Δ N s labels log

def initial (N p s labels : Term n) (sync : Proof Δ (.eq (size labels) (clock s))) :
    State Δ N p s .zero .zero .zero .zero labels :=
  ⟨Check.initial _ _ _ _,sync,Entries.nil _ _⟩

variable (old : State Δ N p s book log vault shelf labels)
include old

def State.draw (x k : Term n) :
    State Δ N p (output N s x k) book log vault shelf (next labels k) :=
  ⟨old.archive.draw x k,old.trace.draw x k⟩

def State.trip (a d u v j z : Term n) :
    State Δ N p (result s a d u v j z) book log vault shelf labels :=
  ⟨old.archive.trip a d u v j z,old.trace.trip a d u v j z⟩

def State.cut (g pc : Term n)
    (ok : Proof Δ (provesAt Library.rule l (push f ctx)))
    (rows : Proof Δ (Archive.env N p s ctx xs a))
    (links : Proof Δ (availableNow log ctx a refs))
    (nums : Proof Δ (Frozen.live w ctx a refs))
    (certs : Proof Δ (Cert.covers (world N p s) (scope log) ctx xs kids))
    (marks : Proof Δ (Frozen.Shadow.covers w ctx kids zs)) :
    State Δ N p (Exit.dst N s g) (Ledger.insert N s g ctx xs a book)
      (Links.add N s g f ctx pc w xs l a refs log) (snoc vault kids) (snoc shelf zs) (next labels (.numeral 2)) :=
  ⟨old.archive.cut g pc ok rows links nums certs marks,old.trace.cut g pc w xs a refs ok⟩

def State.insert (x y : Term n)
    (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3)))
    (live : Proof Δ (Env.live (count s) (Env.obj w)))
    (sc : Proof Δ (fitsAt (inc (size (Env.obj w))) c))
    (paid : Proof Δ (Internal.lower N (required (.unary TriggerKeys.insertKey (pair i (pair b c)))))) :
    let u := post N s x .zero
    let v := post N u y .zero
    let first := Mixed.after N u y log (leftHole c) (frameAt w (count s) (clock s) c 3 1)
    let second := Mixed.after N v y first (rightHole c) (frameAt w (count s) (clock s) c 4 1)
    State Δ N p (post N v y .zero) (Mixed.ledgerAt N v y (Mixed.ledgerAt N u y book))
      second (snoc (snoc vault .zero) .zero) (snoc (snoc shelf .zero) .zero)
      (insertionTape labels c (Env.obj w)) :=
  ⟨Scope.insertion x y _ _ old.archive room live sc,old.trace.insert x y w sc paid⟩

def State.collect (x : Term n)
    (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3)))
    (live : Proof Δ (Env.live (count s) (Env.obj w)))
    (idx : Proof Δ (Inputs.inRange (Env.obj w) a))
    (sc : Proof Δ (fitsAt (inc (inc (size (Env.obj w)))) c))
    (paid : Proof Δ (Internal.lower N (required (.unary TriggerKeys.collectKey (pair a c))))) :
    let u := output N s x (.numeral 4)
    let fr := frameAt w (count s) (clock s) (pair a c) 5 5
    State Δ N p (post N u x .zero) (Mixed.ledgerAt N u x book)
      (Mixed.after N u x log (colHole a c) fr) (snoc vault .zero) (snoc shelf .zero)
      (collectionTape labels) :=
  ⟨Scope.collection x _ old.archive room live idx sc,old.trace.collect x w sc paid⟩
end Origin
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
