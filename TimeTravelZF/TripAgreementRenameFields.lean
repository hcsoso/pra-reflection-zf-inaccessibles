import TimeTravelZF.TripAgreementRenameFrame

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Relabel
open Rename (act)
variable {op : Program 2}
open Archive.Links.Cert.Vault.Dynamic (reveal)
open Archive.Links.Cert.Vault.Dynamic.Project (splitPair)
open Archive.Links.Signature (pastTag)

def before {m l : Nat} {ys : Fin m → Term n} {p q : Program m} (b : Program m)
    (tag : Proof Δ (.eq (.app p ys) i)) (lo : Proof Δ (Internal.lower (.numeral l) i))
    (out : Proof Δ (.eq (.app q ys) x)) :
    Proof Δ (.eq (.app (ifLt p (constNat m (l+1)) q b) ys) x) := by
  have pos := Proof.impElim (zeroCases _) (diffLive (incBound lo))
  exact takeSucc _ _ _ ys ((binaryComp .sub _ _ ys (numeralEquation ys (l+1)) tag).eqTrans pos) out

variable (H : Frame Δ op f r g t z q k u v)
include H

def Frame.tag : Proof Δ (.eq (hd f) (hd g)) := .conjLeft (expose H.old)

def Frame.outputTag : Proof Δ (.eq (hd z) (hd g)) := by
  let ys := Rename.Target.args op g t k
  have tag := firstEq (Rename.Target.code (Δ := Δ) op g t k)
  have e := courseEquation (Δ := Δ) (Rename.Target.step op) (Rename.key g t) k
  unfold Rename.Target.step at e
  exact (mapOne .leftCode (mapOne .pred (H.target.symmEq.eqTrans
    (e.eqTrans (binaryComp .nodeCode _ _ ys tag (.refl _)))))).eqTrans (headEq _ _)

def Frame.pairedOutput (lo : Proof Δ (Internal.lower (.numeral 2) (hd g))) :
    Proof Δ (.eq (tl z) (pair (act op k t (lhs g)) (act op k t (rhs g)))) := by
  let ys := Rename.Target.args op g t k
  have h := Rename.Target.code (Δ := Δ) op g t k
  have tag := firstEq h
  have arg := moreEq h
  have L := Rename.Target.actEq (unaryComp .leftCode _ ys arg)
  have R := Rename.Target.actEq (unaryComp .rightCode _ ys arg)
  have e := H.target.symmEq.eqTrans (courseEquation (Rename.Target.step op) (Rename.key g t) k)
  unfold Rename.Target.step at e
  have out := e.eqTrans (binaryComp .nodeCode _ _ ys tag
    (before (l := 2) _ tag lo (binaryComp .pairCode _ _ ys L R)))
  exact (mapOne .rightCode (mapOne .pred out)).eqTrans (tailEq _ _)

def Frame.singleField (hi : Proof Δ (Internal.lower (hd g) (.numeral 3)))
    (lo : Proof Δ (Internal.lower (.numeral 4) (hd g))) :
    Proof Δ (.eq (tl z) (act op k t (tl g))) := by
  let ys := Rename.Target.args op g t k
  have h := Rename.Target.code (Δ := Δ) op g t k
  have tag := firstEq h
  have e := H.target.symmEq.eqTrans (courseEquation (Rename.Target.step op) (Rename.key g t) k)
  unfold Rename.Target.step at e
  have out := e.eqTrans (binaryComp .nodeCode _ _ ys tag (pastTag 3 _ tag hi
    (before (l := 7) _ tag (extendBound (Raise.numeralLe 4 7 (by decide)) lo)
      (before (l := 4) _ tag lo (Rename.Target.actEq (moreEq h))))))
  exact (mapOne .rightCode (mapOne .pred out)).eqTrans (tailEq _ _)

def Frame.output (e : Proof Δ (.eq g a)) (out : Proof Δ (.eq (Rename.Target.entry op a t k) b)) :
    Proof Δ (.eq z b) :=
  H.target.symmEq.eqTrans ((mapTwo (paramCourse (Rename.Target.step op))
    (mapTwo .pairCode e (.refl _)) (.refl _)).eqTrans out)
end Relabel
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
