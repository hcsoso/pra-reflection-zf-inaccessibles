import TimeTravelZF.LinkVaultSpecialSupportCheckReturn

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
variable {gate : Program 1} {shelf zs : Term n}

structure ArchiveState (Δ : List (Formula n)) (gate : Program 1)
    (N p s book log vault shelf : Term n) where
  saved : Mixed.Saved Δ gate N p s book log vault shelf
  pages : Proof Δ (valid N s log)

def initial (gate : Program 1) (N p s : Term n) :
    ArchiveState Δ gate N p s .zero .zero .zero .zero :=
  ⟨Mixed.empty _ _ _ _,Entries.nil _ _⟩

variable (old : ArchiveState Δ gate N p s book log vault shelf)
include old

def ArchiveState.draw (x k : Term n) :
    ArchiveState Δ gate N p (output N s x k) book log vault shelf :=
  ⟨old.saved.draw x k,Check.draw x k old.pages⟩

def ArchiveState.trip (a d u v j z : Term n) :
    ArchiveState Δ gate N p (result s a d u v j z) book log vault shelf :=
  ⟨old.saved.trip a d u v j z,Check.trip a d u v j z old.pages⟩

def ArchiveState.cut (g pc : Term n)
    (ok : Proof Δ (provesAt Library.rule l (push f ctx)))
    (rows : Proof Δ (Archive.env N p s ctx xs a))
    (links : Proof Δ (availableNow log ctx a refs))
    (nums : Proof Δ (Frozen.live w ctx a refs))
    (certs : Proof Δ (Cert.covers (world N p s) (scope log) ctx xs kids))
    (marks : Proof Δ (Frozen.Shadow.covers w ctx kids zs)) :
    ArchiveState Δ gate N p (Exit.dst N s g) (Ledger.insert N s g ctx xs a book)
      (Links.add N s g f ctx pc w xs l a refs log) (snoc vault kids) (snoc shelf zs) :=
  ⟨old.saved.cut g pc ok rows links nums certs marks,Check.cut g pc w xs a refs old.pages ok⟩

def ArchiveState.insertion (x y w c f h : Term n)
    (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3)))
    (L : let u := post N s x .zero
         let fr := frameAt w (count s) (clock s) c 3 1
         Proof Δ (Mixed.guarded gate fr (Mixed.entryAt N u y log f fr)))
    (R : let u := post N s x .zero
         let v := post N u y .zero
         let first := Mixed.after N u y log f (frameAt w (count s) (clock s) c 3 1)
         let fr := frameAt w (count s) (clock s) c 4 1
         Proof Δ (Mixed.guarded gate fr (Mixed.entryAt N v y first h fr))) :
    let u := post N s x .zero
    let v := post N u y .zero
    let first := Mixed.after N u y log f (frameAt w (count s) (clock s) c 3 1)
    let second := Mixed.after N v y first h (frameAt w (count s) (clock s) c 4 1)
    ArchiveState Δ gate N p (post N v y .zero) (Mixed.ledgerAt N v y (Mixed.ledgerAt N u y book))
      second (snoc (snoc vault .zero) .zero) (snoc (snoc shelf .zero) .zero) :=
  ⟨((old.saved.draw x (.numeral 2)).record L).record R,insertionLog x y w c f h old.pages room⟩

def ArchiveState.collection (x w a c f : Term n)
    (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3)))
    (earlyArg : Proof Δ (Internal.lower (count s) (inc (Env.get (Env.obj w) a))))
    (ok : let u := output N s x (.numeral 4)
          let fr := frameAt w (count s) (clock s) (pair a c) 5 5
          Proof Δ (Mixed.guarded gate fr (Mixed.entryAt N u x log f fr))) :
    let u := output N s x (.numeral 4)
    let fr := frameAt w (count s) (clock s) (pair a c) 5 5
    ArchiveState Δ gate N p (post N u x .zero) (Mixed.ledgerAt N u x book)
      (Mixed.after N u x log f fr) (snoc vault .zero) (snoc shelf .zero) :=
  ⟨(old.saved.draw x (.numeral 4)).record ok,collectionLog x w a c f old.pages room earlyArg⟩
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
