import TimeTravelZF.CounterAction
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Numerals
open Rename
variable {r k i j u v : Term n} {f : Program 2}

variable {w : Term n}

def memAt (w : Term n) := joinCode 1 .zero (.unary .succ w)
def body (i w : Term n) := sourceJoin (memAt w) (num i)
def existsNum (i w : Term n) := existsCode (body i w)
def successorBody (i : Term n) := sourceJoin (num i) rel
def reversedRel : Term n := shapeTerm 0 (twoSlots .one .zero) (ZF.Omega.successor 0 1)

def joinEq (e : Proof Δ (.eq x y)) (h : Proof Δ (.eq u v)) :
    Proof Δ (.eq (sourceJoin x u) (sourceJoin y v)) :=
  mapTwo .nodeCode (.refl _) (mapTwo .pairCode e h)

def actSucc (a x y : Term n) :
    Proof Δ (.eq (act instantiateIndex (Rename.key a x) a (.unary .succ y)) y) :=
  (startAction _ _ _ _).eqTrans ((Inst.indexEq _ _).eqTrans
    ((succBranch _ _ _).eqTrans (predSucc _)))

def remapMember (w : Term n) (h : Proof Δ (.eq (act f k r .zero) .zero))
    (e : Proof Δ (.eq (act f k r (.unary .succ w)) (.unary .succ x))) :
    Proof Δ (.eq (Rename.entry f (memAt w) r k) (memAt x)) :=
  (atAtom f 1 (by decide) _ _ _ _).eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .pairCode h e))

def liftExists (i w : Term n) (room : Room Δ (existsNum i w) r k)
    (h : Proof Δ (.eq (act f k r w) (.unary .succ w))) :
    Proof Δ (.eq (Rename.entry f (existsNum i w) r k) (existsNum i (.unary .succ w))) := by
  have below := downRoom room
  have z := downZero f room
  have sh := (mapThree (underBinders f) (.refl (.unary .succ w))
    (room.deeper (bodySmaller _ _)) (.refl (.unary .rightCode k))).eqTrans
      ((underSucc f _ _ _).eqTrans (mapOne .succ h))
  have keep := fixed (below.below (rightSmaller _ _ _)) z
  exact (atExists _ _ _ _ room.fits).eqTrans (mapTwo .nodeCode (.refl _)
    ((atJoin _ _ _ _ _ below.fits).eqTrans (joinEq (remapMember w z sh) keep)))

def liftDenial (i w : Term n) :
    Proof Δ (.eq (.unary formulaLift (negCode (existsNum i w)))
      (negCode (existsNum i (.unary .succ w)))) := by
  let a := negCode (existsNum i w)
  have room := initial (Δ := Δ) a .zero
  exact (liftStart _).eqTrans ((atNeg _ _ _ _ room.fits).eqTrans
    (mapTwo .nodeCode (.refl _) (liftExists i w (room.below (bodySmaller _ _)) (liftAt _ _))))

def useMember (i w : Term n) :
    Proof Δ (.eq (.binary formulaInstantiate (body (.unary .succ i) (.unary .succ w)) .zero)
      (sourceJoin (memAt w) (existsCode (successorBody i)))) := by
  let a := body (.unary .succ i) (.unary .succ w)
  have room := initial (Δ := Δ) a .zero
  have z := substAt (Δ := Δ) a .zero
  have l := remapMember (.unary .succ w) z (actSucc _ _ _)
  have r := fixed (room.below (rightSmaller _ _ _)) z
  exact (Rename.launch _ _ _).eqTrans ((atJoin _ _ _ _ _ room.fits).eqTrans
    (joinEq l (r.eqTrans (nextEq i))))

def flipRel (a : Term n) (room : Room Δ rel a (Rename.key a .one)) :
    Proof Δ (.eq (Rename.entry instantiateIndex rel a (Rename.key a .one)) reversedRel) := by
  have m : Matches Δ instantiateIndex a (Rename.key a .one) 2 Term.numeral (twoSlots .one .zero) := by
    intro j lt
    match j with
    | 0 => exact substAt _ _
    | 1 => exact actSucc _ _ .zero
    | j+2 => exact False.elim (by omega)
  exact (pureAction instantiateIndex).onTemplate (ZF.Omega.successor 0 1)
    (ZF.Omega.scoped_successor (by decide : 0 < 2) (by decide)) room m

def useNum (i : Term n) :
    Proof Δ (.eq (.binary formulaInstantiate (successorBody i) .one)
      (sourceJoin (.unary formulaLift (num i)) reversedRel)) := by
  have room := initial (Δ := Δ) (successorBody i) .one
  have l := numeralsAgree (room.below (leftSmaller _ _ _)) (substAt _ _)
  have r := flipRel _ (room.below (rightSmaller _ _ _))
  exact (Rename.launch _ _ _).eqTrans ((atJoin _ _ _ _ _ room.fits).eqTrans (joinEq l r))

end Numerals

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
