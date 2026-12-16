import TimeTravelZF.LinkVaultShadowRoute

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
namespace Frozen
open Correspondence
local notation "numeric" => Library.Partial.Walk.code
namespace Shadow
variable {q e : Term n}
namespace Route
variable {send : Bool}
def earlier (ih : Proof Δ (below send s w a u j i))
    (lt : Proof Δ (Internal.lower i (.unary .succ (index c h z))))
    (old : Proof Δ (Cert.valid s w f x c)) (same : Proof Δ (compatible f h))
    (ok : Proof Δ (valid q c z)) : Proof Δ (valid q (image send a u j c h) z) := by
  have e := (Test.correct _ (free send)).take
    ((testEq send _ _ _ _ _ _ _ _).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at e
  have ids := identify (Proof.conjLeft old)
  have root := Cert.relabel (Proof.conjLeft ids).symmEq (Proof.conjRight ids).symmEq old
  have comp := Links.join (formulaEq (Proof.conjLeft ids)) same
  have tag := (mapOne .leftCode (mapOne .pred (Proof.conjLeft ok))).eqTrans (headEq _ _)
  exact change tag (.impElim (.impElim (.impElim e root) comp) (change tag.symmEq ok))

def advance (ih : Proof Δ (below send s w a u j i))
    (one : Proof Δ (claim send s w a u j (fst (fst i)) (snd (fst i)) (snd i))) :
    Proof Δ (below send s w a u j (.unary .succ i)) := by
  rw [← inst] at one
  have ok := (testEq send _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free send)).give one)
  have idx := (mapTwo .pairCode (PairRange.allPairs (Δ := Δ) (fst i)) (.refl (snd i))).eqTrans
    (PairRange.allPairs i)
  exact (Inputs.yes ((mapTwo (test send) idx.symmEq (.refl _)).eqTrans ok)).eqTrans ih

def table (send : Bool) (a u j c h : Term n) :=
  if send then Transport.prior a u j c h else Retype.prior c h
def left (send : Bool) (a u j c h : Term n) :=
  Transport.child c h (table send a u j c h) (lhs c) (Transport.firstTarget h)
def right (send : Bool) (a u j c h : Term n) :=
  Transport.child c h (table send a u j c h) (rhs c) (rhs h)
def readChild (send : Bool) (a u j : Term n)
    (lt : Proof Δ (Internal.lower (Transport.address c h) (.unary .succ (Transport.address b f)))) :
    Proof Δ (.eq (Transport.child c h (table send a u j c h) b f) (image send a u j b f)) := by
  cases send
  · exact Retype.readChild lt
  · exact Transport.readChild _ _ _ lt

def replace (eq : Proof Δ (.eq b c)) (ok : Proof Δ (valid q c z)) :
    Proof Δ (valid q b z) :=
  .conjIntro (.conjLeft ok) ((mapTwo (paramCourse Shadow.step)
    (mapTwo .pairCode eq (.refl _)) (.refl _)).eqTrans (.conjRight ok))

def leftAt (ih : Proof Δ (below send s w a u j (index c h z)))
    (stamp : Proof Δ (stamped e z))
    (lt : Proof Δ (Internal.lower (Transport.address c h) (.unary .succ (Transport.address (lhs c) g))))
    (target : Proof Δ (.eq (Transport.firstTarget h) g))
    (old : Proof Δ (Cert.valid s w f x (lhs c))) (same : Proof Δ (compatible f g))
    (ok : Proof Δ (valid q (lhs c) (lhs z))) :
    Proof Δ (valid q (left send a u j c h) (lhs z)) := by
  have bound := Compare.smaller lt (replaceBound stamp.symmEq (.refl _) (leftSmaller _ _ _))
  have redirect := mapThree .readTable (.refl (Transport.address c h)) (.refl (table send a u j c h))
    (mapTwo .pairCode (.refl (lhs c)) target)
  exact replace (redirect.eqTrans (readChild send a u j lt)) (earlier ih bound old same ok)
end Route
end Shadow
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
