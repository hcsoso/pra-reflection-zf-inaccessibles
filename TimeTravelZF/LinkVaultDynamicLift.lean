import TimeTravelZF.LinkVaultDynamicApply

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
namespace Dynamic
open Library.Partial.Walk
variable {src : Bool} {R : Formula n}
open Frozen Frozen.Shadow Correspondence
variable {zs shelf : Term n} {driver : Program 4}
local notation "numeric" => Library.Partial.Walk.code
open Cert.Retype
def lifting (w x f : Term n) :
    Proof Δ (agreement w (Env.extended false w x) f (.unary Commute.targetLift f)) := by
  let ys : Fin 1 → Term n := Fin.cases f Fin.elim0
  have e := binaryComp (Δ := Δ) (Commute.targetRename liftIndex) (.proj 0) (.zero 1) ys
    (.equation (.proj 0 ys)) (.equation (.zero ys))
  exact (Project.invariant liftIndex f .zero w).eqTrans
    (Frozen.codeEq (w := w) (v := Env.extended false w x)
      (Proof.conjRight (Env.extendEq false w x)).symmEq e.symmEq)

def moveLink (same : Proof Δ (compatible f h)) (link : Proof Δ (agreement w v f h))
    (old : Proof Δ (row Frozen.test w f a r)) : Proof Δ (row Frozen.test v h a r) := by
  let P := Formula.eq (hd h) (.numeral 8)
  have tag := (PRA.under P (Proof.conjLeft (weak same))).eqTrans assumeEq
  have prev := Proof.impElim (PRA.under P (Frozen.take old)) tag
  exact Frozen.give (.impIntro ((Proof.impElim (PRA.under P (deniedLink same link)) assumeEq).eqTrans prev))

def soundAt (x : Term n) (old : Proof Δ (Library.Eval.sound w ctx))
    (lt : Proof Δ (inRange (imageOf Commute.targetLift ctx) i)) :
    Proof Δ (atIndex Library.Eval.test (Env.extended false w x) (imageOf Commute.targetLift ctx)
      (imageOf Commute.targetLift ctx) (imageOf Commute.targetLift ctx) i) := by
  have hit := Retype.original lt
  have prev := Library.Eval.take (atRow old hit)
  exact Inputs.change (atPosition Commute.targetLift hit).symmEq (.refl _) (.refl _)
    (Library.Eval.give _ _ (transfer (liftCompatible _) (lifting _ x _) prev))

def frozenAt (x : Term n) (old : Proof Δ (aligned Frozen.test w ctx a refs))
    (lt : Proof Δ (inRange (imageOf Commute.targetLift ctx) i)) :
    Proof Δ (atIndex Frozen.test (Env.extended false w x) (imageOf Commute.targetLift ctx) a refs i) := by
  have hit := Retype.original lt
  exact Inputs.change (atPosition Commute.targetLift hit).symmEq (.refl _) (.refl _)
    (moveLink (liftCompatible _) (lifting _ x _) (atRow old hit))

def liftLive (x : Term n) (old : Proof Δ (Frozen.live w ctx a refs)) :
    Proof Δ (Frozen.live (Env.extended false w x) (imageOf Commute.targetLift ctx) a refs) := by
  have len := (Retype.length (Δ := Δ) Commute.targetLift ctx).symmEq
  have prev := Proof.conjRight old
  exact .conjIntro (Inputs.build (.refl _) (.refl _)
    (.impIntro (soundAt x (PRA.under _ (Proof.conjLeft old)) assumeEq)))
    (Inputs.build ((Proof.conjLeft prev).eqTrans len) ((Proof.conjLeft (Proof.conjRight prev)).eqTrans len)
      (.impIntro (frozenAt x (PRA.under _ prev) assumeEq)))
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
