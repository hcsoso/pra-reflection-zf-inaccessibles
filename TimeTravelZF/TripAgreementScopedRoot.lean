import TimeTravelZF.TripAgreementScopedInduction

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Scoped
open Rename.Embed (embedded)
variable {E : Formula n}
def big (f : Term n) := larger f (embedded f)

structure Reads (s d x y : Term n) (E : Formula n) where
  get : ∀ {Γ : List (Formula n)} {i : Term n}, Proof Γ E →
    Proof Γ (Internal.lower d (.unary .succ i)) → Proof Γ (agrees s (Env.get x i) (Env.get y i))

def residual (bound : Proof Δ (Internal.lower (plus a d) (.unary .succ i)))
    (free : Proof Δ (Internal.lower i a)) :
    Proof Δ (Internal.lower d (.unary .succ (Occurrence.index i a))) := by
  let gap := Term.binary .sub (plus a d) (.unary .succ i)
  have e := (addAssoc a (.unary .succ (Occurrence.index i a)) gap).symmEq.eqTrans
    ((mapTwo .add ((addSucc _ _).eqTrans (mapOne .succ free)) (.refl gap)).eqTrans bound)
  exact fitOfGap ((cancelFirst a _).symmEq.eqTrans
    ((mapTwo .sub e (.refl a)).eqTrans (cancelFirst a d)))

def Reads.rule (H : Reads s d x y E) (l : Term n) : Rule (pair d (world l s x y)) E where
  slot := by
    intro Γ i r ev h
    let k := pair d (world l s x y)
    have eq := pairFields.right (Γ := Γ) d (world l s x y)
    have C := Joint.context (Δ := Γ) l s x y r
    have D := (mapTwo .sub (mapOne .leftCode eq) (.refl r)).eqTrans C.level
    have X := (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode eq))).eqTrans C.left
    have Y := (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode eq))).eqTrans C.right
    have S := (mapOne .leftCode (mapOne .rightCode eq)).eqTrans C.state
    have context : Context Γ (snd k) r s (.binary .sub l r) x y := ⟨S,D,X,Y⟩
    have bound := replaceBound (mapTwo .add D (pairFields.left _ _)) (.refl _) h
    refine context.give (.conjIntro (.impIntro (.refl _)) (.impIntro (.conjIntro assumeEq ?_)))
    exact H.get (PRA.under _ ev) (residual (PRA.under _ bound) assumeEq)

def root (sc : Proof Δ (fitsAt d f)) (ev : Proof Δ E)
    (reads : Reads (rise s) (rise d) (rise x) (rise y) E.weaken) :
    Proof Δ (ObjectWalk.compare (embedded f) (embedded f) s x y) := by
  let l := big f
  let k := pair d (world l s x y)
  have eq := pairFields.right (Γ := Δ) d (world l s x y)
  have C := start (Δ := Δ) s l x y
  have D := (mapTwo .sub (mapOne .leftCode eq) (.refl l)).eqTrans C.level
  have lev := (mapTwo .add D (pairFields.left d (world l s x y))).eqTrans (zeroAdd d)
  have cap := (mapOne .leftCode eq).eqTrans (pairFields.left _ _)
  have bounds := maxBounds (Δ := Δ) f (embedded f)
  have L : Rename.Room Δ (embedded f) l (snd k) :=
    ⟨.conjRight bounds,replaceBound cap.symmEq (.refl _) (withinSelf _)⟩
  have rule : Rule (rise k) E.weaken := by
    simpa only [k,world,pair,rise,Term.rename_binary] using reads.rule (rise l)
  have h := earlier (all ev rule (.unary .succ (pair f l))) (withinSelf _)
    (.conjLeft bounds) L (liveEq (mapTwo scopedZF lev.symmEq (.refl _)) sc)
  have R : Rename.Room Δ (embedded f) l (world l s x y) :=
    ⟨L.fits,replaceBound (mapOne .leftCode eq) (.refl _) L.cap⟩
  exact Pass.reset R R.fits C ((mapTwo (paramCourse ObjectWalk.step) (.refl _) eq.symmEq).eqTrans h)
end Scoped
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
