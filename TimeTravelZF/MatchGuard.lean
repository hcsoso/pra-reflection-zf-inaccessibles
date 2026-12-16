import TimeTravelZF.MatchPack

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Match
open Script.Scan Lowering Single ZF.Bisimulation
open Commute (delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)


def outside (d a : Term n) := Term.ternary .ifZero (.binary scopedZF d a) .one .zero
def bounds (z : Params (Term n)) (a : Term n) :=
  Term.binary .add (.binary .sub a z.fuel)
    (.binary .add (.binary .sub z.fuel (.unary .leftCode z.u))
      (.binary .sub z.fuel (.unary .leftCode z.v)))

def indices (s t : Program 2) (z : Params (Term n)) :=
  Term.binary .add
    (.binary .add (delta (Rename.depth z.u z.fuel) z.level) (delta (Rename.depth z.v z.fuel) z.level))
    (Align.test z.x z.y (.binary s .zero (.unary .rightCode z.u))
      (.binary t .zero (.unary .rightCode z.v)))

def limits (z : Params (Term n)) (l r : Term n) :=
  Term.binary .add (.binary .add (outside z.d l) (outside z.d r))
    (.binary .add (.binary .sub z.r z.m) (.binary .sub (.binary .pairCode l r) z.r))

def guard (s t : Program 2) (z : Params (Term n)) (a : Term n) :=
  Term.binary .add (.binary .add (outside z.e a) (bounds z a))
    (.binary .add (indices s t z) (limits z (z.lhs s t a) (z.rhs s t a)))

variable {s t : Program 2} {q : Program 3} {z : Params (Term n)} {a b l r : Term n}

def inside {d : Term n} (h : Proof Δ (fitsAt d a)) : Proof Δ (.eq (outside d a) .zero) :=
  (mapThree .ifZero (Proof.impElim (zeroCases _) h) (.refl .one) (.refl .zero)).eqTrans (succBranch _ _ _)

def insideOfZero {d : Term n} (h : Proof Δ (.eq (outside d a) .zero)) : Proof Δ (fitsAt d a) :=
  .impIntro (.impElim (.succNotZero .zero)
    (((mapThree .ifZero assumeEq (.refl .one) (.refl .zero)).eqTrans (zeroBranch _ _)).symmEq.eqTrans
      (PRA.under _ h)))

def guardIntro (h : Info Δ s t z a) : Proof Δ (.eq (guard s t z a) .zero) :=
  addZeros (addZeros (inside h.src)
    (addZeros (boundZero h.u.fits) (addZeros (boundZero h.u.cap) (boundZero h.v.cap))))
    (addZeros (addZeros (addZeros (deltaIntro h.du) (deltaIntro h.dv)) (Align.intro h.head))
      (addZeros (addZeros (inside h.left) (inside h.right))
        (addZeros (boundZero h.room.cap) (boundZero h.room.fit))))

def guardElim (h : Proof Δ (.eq (guard s t z a) .zero)) : Info Δ s t z a := by
  have root := splitZeros h
  have pre := splitZeros (Proof.conjLeft root)
  have ren := splitZeros (Proof.conjRight pre)
  have caps := splitZeros (Proof.conjRight ren)
  have fit := withinFromSub (Proof.conjLeft ren)
  have rest := splitZeros (Proof.conjRight root)
  have data := splitZeros (Proof.conjLeft rest)
  have offsets := splitZeros (Proof.conjLeft data)
  have lim := splitZeros (Proof.conjRight rest)
  have scopes := splitZeros (Proof.conjLeft lim)
  have room := splitZeros (Proof.conjRight lim)
  exact ⟨insideOfZero (.conjLeft pre),insideOfZero (.conjLeft scopes),insideOfZero (.conjRight scopes),
    ⟨fit,withinFromSub (.conjLeft caps)⟩,⟨fit,withinFromSub (.conjRight caps)⟩,
    deltaElim (.conjLeft offsets),deltaElim (.conjRight offsets),Align.elim (.conjRight data),
    ⟨⟨withinFromSub (.conjLeft room),.refl _,.refl _⟩,withinFromSub (.conjRight room)⟩⟩

def weaken (h : Info Δ s t z a) (P : Formula n) : Info (P :: Δ) s t z a :=
  guardElim (PRA.under P (guardIntro h))

end TreeScan.Match
end TimeTravelZF.Aux.Replay.Numeric.Internal
