import TimeTravelZF.TripAgreementPassBuild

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
def bindings (ex : Proof Δ (.eq x a)) (ey : Proof Δ (.eq y b))
    (old : Proof Δ (ObjectWalk.compare f g s a b)) : Proof Δ (ObjectWalk.compare f g s x y) :=
  (mapTwo (paramCourse ObjectWalk.step) (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode ex ey)))).eqTrans old

def extendObjects (old : Proof Δ (ObjectWalk.compare (tagTerm 10 f) (tagTerm 10 g) s (Env.obj x) (Env.obj y)))
    (wit : Proof Δ (agrees s a b)) :
    Proof Δ (ObjectWalk.compare f g s (Env.obj (Env.extended false x a)) (Env.obj (Env.extended false y b))) :=
  bindings (.conjLeft (Env.extendEq false _ _)) (.conjLeft (Env.extendEq false _ _)) (underObject old wit)

def extendNumbers (m : Term n)
    (old : Proof Δ (ObjectWalk.compare (tagTerm 11 f) (tagTerm 11 g) s (Env.obj x) (Env.obj y))) :
    Proof Δ (ObjectWalk.compare f g s (Env.obj (Env.extended true x m)) (Env.obj (Env.extended true y m))) :=
  bindings (.conjLeft (Env.extendEq true _ _)) (.conjLeft (Env.extendEq true _ _)) (underNumber old)

def afterCopy (a c t p k z : Term n) (ok : Proof Δ (Rows.onNote s u h x y))
    (arg : Proof Δ (inRange h i)) :
    let note := Archive.moved a t u
    let out := Archive.Links.Cert.Vault.Special.Mixed.boardFor (result s a c t p k z) note
    let ys := shift (shift y (width t)) (width (Annotation.page note))
    Proof Δ (.imp (ObjectWalk.compare (tagTerm 10 f) (tagTerm 10 g) out x ys)
      (ObjectWalk.compare f g out (push (Env.get x i) x) (push (Env.get ys i) ys))) :=
  .impIntro (underObject (.logical (.premise .zero))
    (PRA.under _ (Rows.recovered (Rows.copiedNote a c t p k z ok) arg)))

def sealed (l : Proof Δ (validAt (width u) x)) (mid : Proof Δ (validAt (count s) w))
    (r : Proof Δ (validAt (count s) y)) (live : Proof Δ (Travel.slot (history d) x w))
    (down : Proof Δ (mem (pastDown u) (pair x j))) (hit : Proof Δ (same s w y))
    (old : Proof Δ (ObjectWalk.compare (tagTerm 10 f) (tagTerm 10 g) (result s a d u v j z)
      p (shift q (width u)))) :
    Proof Δ (ObjectWalk.compare f g (result s a d u v j z) (push x p) (shift (push y q) (width u))) :=
  bindings (.refl _) (shiftCons _ _ _) (underObject old (memberAgree a v z l mid r live down hit))
end Pass
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
