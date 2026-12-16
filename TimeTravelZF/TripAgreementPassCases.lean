import TimeTravelZF.TripAgreementPassFrame

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Pass
variable {opening : Bool}
open Inputs.Archive.Links.Cert.Vault.Dynamic (reveal)
open Inputs.Archive.Links.Cert.Vault.Dynamic.Project (splitPair)

def smallerBody {m : Nat} (tag : Proof Δ (.eq (hd f) (.numeral (m+1)))) :
    Proof Δ (Internal.lower f (.unary .succ (tl f))) :=
  replaceBound (reveal tag).symmEq (.refl _) (bodySmaller _ _)

def smallerLeft (tag : Proof Δ (.eq (hd f) (.numeral 9))) :
    Proof Δ (Internal.lower f (.unary .succ (lhs f))) :=
  replaceBound (splitPair (j := 8) tag).symmEq (.refl _) (leftSmaller _ _ _)

def smallerRight (tag : Proof Δ (.eq (hd f) (.numeral 9))) :
    Proof Δ (Internal.lower f (.unary .succ (rhs f))) :=
  replaceBound (splitPair (j := 8) tag).symmEq (.refl _) (rightSmaller _ _ _)

variable (H : Frame Δ opening f r g t p q u v a b)
include H

def Frame.tag : Proof Δ (.eq (hd f) (hd g)) := .conjLeft (expose H.ok)

def Frame.single {m : Nat} (tag : Proof Δ (.eq (hd f) (.numeral (m+1))))
    (hit : Proof Δ (access f r g t u (tl f) r (tl g) t)) :
    Proof Δ (access f p g q v (tl f) p (tl g) q) :=
  H.child (smallerBody tag) (smallerBody (H.tag.symmEq.eqTrans tag)) hit

def Frame.both (tag : Proof Δ (.eq (hd f) (.numeral 9))) :
    Proof Δ (.conj (access f p g q v (lhs f) p (lhs g) q)
      (access f p g q v (rhs f) p (rhs g) q)) := by
  have other := H.tag.symmEq.eqTrans tag
  have old := Proof.impElim (.conjLeft (.conjRight (children H.ok))) tag
  exact .conjIntro (H.child (smallerLeft tag) (smallerLeft other) (.conjLeft old))
    (H.child (smallerRight tag) (smallerRight other) (.conjRight old))

def Frame.object (tag : Proof Δ (.eq (hd f) (.numeral 10))) :
    Proof Δ (access f p g q v (tl f) (.unary .pred p) (tl g) (.unary .pred q)) :=
  H.binder (smallerBody (m := 9) tag) (smallerBody (m := 9) (H.tag.symmEq.eqTrans tag))
    (.impElim (.conjLeft (.conjRight (.conjRight (children H.ok)))) tag)

def Frame.run : Proof Δ (ObjectWalk.check f p g q v) := by
  have old := Proof.conjRight (expose H.ok)
  have parts := children H.ok
  refine pack (.conjIntro H.tag (.conjIntro (.conjLeft old)
    (.conjIntro (H.path.atoms (.conjLeft (.conjRight old)))
      (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ((H.weaken _).both assumeEq))
        (.conjIntro (.impIntro ((H.weaken _).object assumeEq)) (.impIntro ?_)))))))
  · exact (H.weaken _).single (m := 7) assumeEq
      (.impElim (PRA.under _ (.conjLeft parts)) assumeEq)
  · exact (H.weaken _).single (m := 10) assumeEq
      (.impElim (PRA.under _ (.conjRight (.conjRight (.conjRight parts)))) assumeEq)
end Pass
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
