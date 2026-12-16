import TimeTravelZF.LinkVaultSpecialMixedIssue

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
open Birth
structure Access (Δ : List (Formula n)) (N p s log f x t r : Term n) where
  value : Proof Δ (ticket N p s f x t)
  index : Proof Δ (pointsTo log (size log) f t r)

def Access.load (ok : Access Δ N p s log f x t r) (old : Saved Δ gate N p s book log vault shelf) :
    Restored Δ gate N p s log vault shelf t r :=
  old.load ok.index

def Access.move (ok : Access Δ N p s log h x t r)
    (call : Proof Δ (useAt N p s y z j a d u v key f l))
    (sub : Proof Δ (Internal.lower (Denials.rank f) (required h))) :
    Access Δ N p (result s a d u v j z) log h (sent j x) (moved a u t) r := by
  have hit := ok.index
  exact ⟨carryTicket call ok.value sub,.conjIntro (.conjLeft hit) (.conjIntro
    ((Proof.conjLeft (Proof.conjRight hit)).eqTrans (mapOne .succ (movedEq _ _ _ _).symmEq))
    (.conjRight (.conjRight hit)))⟩

def collectionAccess (s x w h c p log : Term n) (grade : Proof Δ (Internal.lower N (required f))) :
    let u := output N s x (.numeral 4)
    let fr := frameAt w (count s) h c 5 5
    Access Δ N p (post N u x .zero) (after N u x log f fr) f
      (.ternary TriggerRecord.collection w (pair (count s) h) c) (note N u x fr) (pointer log f) := by
  let u := output N s x (.numeral 4)
  let fr := frameAt w (count s) h c 5 5
  have eq := (Special.collection (Δ := Δ) N s x w h c).eqTrans (Special.physical N u x fr).symmEq
  exact ⟨changePayload eq (issued p fr grade u x),located _ _ _ _ _ _⟩

def insertionAccess (s x y w h c p log : Term n)
    (L : Proof Δ (Internal.lower N (required f))) (R : Proof Δ (Internal.lower N (required b))) :
    let u := output N s x (.numeral 2)
    let v := post N u y .zero
    let leftF := frameAt w (count s) h c 3 1
    let rightF := frameAt w (count s) h c 4 1
    let midLog := after N u y log f leftF
    let finalLog := after N v y midLog b rightF
    let out := Term.ternary TriggerRecord.insertion w (pair (count s) h) c
    Access Δ N p (post N v y .zero) finalLog f (fst out) (note N u y leftF) (pointer log f) ×
    Access Δ N p (post N v y .zero) finalLog b (snd out) (note N v y rightF) (pointer midLog b) := by
  let u := output N s x (.numeral 2)
  let v := post N u y .zero
  let leftF := frameAt w (count s) h c 3 1
  let rightF := frameAt w (count s) h c 4 1
  have eq := Special.insertion (Δ := Δ) N s x y w h c
  have le := (Annotation.head eq).eqTrans (Special.physical N u y leftF).symmEq
  have re := (Annotation.tail eq).eqTrans (Special.physical N v y rightF).symmEq
  exact ⟨⟨changePayload le (laterTicket y .one (issued p leftF L u y)),
    laterHit _ (located _ _ _ _ _ _)⟩,
    ⟨changePayload re (issued p rightF R v y),located _ _ _ _ _ _⟩⟩
end Mixed
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
