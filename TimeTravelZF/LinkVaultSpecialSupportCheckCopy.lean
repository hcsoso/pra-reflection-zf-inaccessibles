import TimeTravelZF.LinkVaultSpecialSupportCheckArchive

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
def header (y z j a d u v pc l w xs : Term n) :
    let t := Annotation.encode y z j a d u v pc l w xs
    Proof Δ (.conj (.eq (Annotation.left t) l) (.eq (Annotation.frame t) w)) := by
  have e := Proof.refl (Δ := Δ) (Annotation.encode y z j a d u v pc l w xs)
  have step := Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail e)))))))
  exact .conjIntro (Annotation.head step) (Annotation.head (Annotation.tail step))

def tagged (t : Term n) (m : Nat) :=
  Formula.conj (.eq (Annotation.left t) .zero) (.eq (which (Annotation.frame t)) (.numeral m))

def tagEq {m : Nat} (h : Proof Δ (.eq x y)) (e : Proof Δ (.eq (which y) (.numeral m))) :
    Proof Δ (.eq (which x) (.numeral m)) :=
  (mapOne .leftCode (mapOne .pred (mapOne .leftCode h))).eqTrans e

def tagNote (N s x w v k c : Term n) (m : Nat) :
    Proof Δ (tagged (Mixed.note N s x (Env.saved w v (pair (tagTerm m c) k))) m) := by
  let q := originAt N s x
  have h := header (Δ := Δ) (count q) (inc (count q)) (count q) (fresh N q) (mark N q)
    (snd (roof N q)) (fresh N q) .zero .zero (Env.saved w v (pair (tagTerm m c) k)) .zero
  exact .conjIntro (.conjLeft h) (tagEq (.conjRight h) (savedTag _ _ _ _ _))

def tagMoved {m : Nat} (a u : Term n) (e : Proof Δ (tagged t m)) :
    Proof Δ (tagged (moved a u t) m) := by
  have h := header (Δ := Δ) (plus (width u) (keyDot t)) (plus (width u) (markDot t))
    (origin t) (copy (keyData t) (width u) (cap a)) (copy (markData t) (width u) (cap a))
    (Annotation.page t) (Annotation.pivot t) (counter t) (Annotation.left t)
    (Annotation.frame t) (Annotation.deps t)
  exact .conjIntro ((Proof.conjLeft h).eqTrans (.conjLeft e)) (tagEq (.conjRight h) (.conjRight e))

def copiedCollection (old : Proof Δ (valid N s log))
    (acc : Mixed.Access Δ N p s log h x t r) (tag : Proof Δ (tagged t 5))
    (call : Proof Δ (Mixed.useAt N p s y z j a d u v key f l))
    (sub : Proof Δ (Internal.lower (Denials.rank f) (required h))) :
    Returned Δ N (result s a d u v j z) (moved a u t) .one := by
  have next := tagMoved a u tag
  exact readCollection (trip a d u v j z old) (acc.move call sub).index
    (.conjLeft next) (.conjRight next)

def insertionTest (x y w c p : Term n) (old : Proof Δ (valid N s log))
    (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3)))
    (L : Proof Δ (Internal.lower N (required f))) (R : Proof Δ (Internal.lower N (required h))) :
    let u := post N s x .zero
    let v := post N u y .zero
    let last := post N v y .zero
    Returned Δ N last (Mixed.note N u y (frameAt w (count s) (clock s) c 3 1)) .zero ×
    Returned Δ N last (Mixed.note N v y (frameAt w (count s) (clock s) c 4 1)) .zero := by
  have rows := insertionLog x y w c f h old room
  have acc := Mixed.insertionAccess s x y w (clock s) c p log L R
  have l := tagNote (Δ := Δ) N (post N s x .zero) y w (plus (count s) .one) (plus (clock s) .one) c 3
  have r := tagNote (Δ := Δ) N (post N (post N s x .zero) y .zero) y w
    (plus (count s) .one) (plus (clock s) .one) c 4
  exact ⟨readLeft rows acc.1.index (.conjLeft l) (.conjRight l),
    readRight rows acc.2.index (.conjLeft r) (.conjRight r)⟩

def collectionTest (x w a c p : Term n) (old : Proof Δ (valid N s log))
    (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3)))
    (earlyArg : Proof Δ (Internal.lower (count s) (inc (Env.get (Env.obj w) a))))
    (grade : Proof Δ (Internal.lower N (required f))) :
    let u := output N s x (.numeral 4)
    let fr := frameAt w (count s) (clock s) (pair a c) 5 5
    Returned Δ N (post N u x .zero) (Mixed.note N u x fr) .one := by
  have rows := collectionLog x w a c f old room earlyArg
  have acc := Mixed.collectionAccess s x w (clock s) (pair a c) p log grade
  have e := tagNote (Δ := Δ) N (output N s x (.numeral 4)) x w
    (plus (count s) (.numeral 5)) (plus (clock s) (.numeral 5)) (pair a c) 5
  exact readCollection rows acc.index (.conjLeft e) (.conjRight e)
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
