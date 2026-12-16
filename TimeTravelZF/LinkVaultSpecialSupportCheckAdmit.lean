import TimeTravelZF.LinkVaultSpecialSupportCheckGate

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
namespace Scope
def leftForm (ok : Proof Δ (oneArg v x c)) : Proof Δ (form v x (.numeral 3) c) :=
  .conjIntro (.impIntro (.absurd (.impElim (branchAssumption _) (.refl _))))
    (.conjIntro (.impIntro (PRA.under _ ok))
      (.conjIntro (off (m := 3) (.refl _) (by decide)) (off (m := 3) (.refl _) (by decide))))

def rightForm (ok : Proof Δ (oneArg v x c)) : Proof Δ (form v x (.numeral 4) c) :=
  .conjIntro (.impIntro (.impIntro (.absurd (.impElim (branchAssumption _) (.refl _)))))
    (.conjIntro (off (m := 4) (.refl _) (by decide))
      (.conjIntro (.impIntro (PRA.under _ ok)) (off (m := 4) (.refl _) (by decide))))

def collectForm (ok : Proof Δ (twoArgs v x c)) : Proof Δ (form v x (.numeral 5) c) :=
  .conjIntro (.impIntro (.impIntro (.refl _)))
    (.conjIntro (off (m := 5) (.refl _) (by decide))
      (.conjIntro (off (m := 5) (.refl _) (by decide)) (.impIntro (PRA.under _ ok))))

def insertArgs (live : Proof Δ (Env.live (count s) (Env.obj w)))
    (sc : Proof Δ (fitsAt (inc (size (Env.obj w))) c)) :
    Proof Δ (oneArg (plus (count s) .one) (Env.obj w) c) :=
  .conjIntro (Support.early _ live) sc

def collectArgs (live : Proof Δ (Env.live (count s) (Env.obj w)))
    (idx : Proof Δ (Inputs.inRange (Env.obj w) a))
    (sc : Proof Δ (fitsAt (inc (inc (size (Env.obj w)))) c)) :
    Proof Δ (twoArgs (plus (count s) (.numeral 5)) (Env.obj w) (pair a c)) :=
  .conjIntro (beforeRoof live) (.conjIntro
    (replaceBound (.refl _) (mapOne .succ (pairFields.left _ _).symmEq) idx)
    (liveEq (mapTwo scopedZF (.refl _) (pairFields.right _ _).symmEq) sc))

variable {shelf : Term n}

def insertion (x y f h : Term n) (old : ArchiveState Δ gate N p s book log vault shelf)
    (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3)))
    (live : Proof Δ (Env.live (count s) (Env.obj w)))
    (sc : Proof Δ (fitsAt (inc (size (Env.obj w))) c)) :
    let u := post N s x .zero
    let v := post N u y .zero
    let first := Mixed.after N u y log f (frameAt w (count s) (clock s) c 3 1)
    let second := Mixed.after N v y first h (frameAt w (count s) (clock s) c 4 1)
    ArchiveState Δ gate N p (post N v y .zero) (Mixed.ledgerAt N v y (Mixed.ledgerAt N u y book))
      second (snoc (snoc vault .zero) .zero) (snoc (snoc shelf .zero) .zero) := by
  have ok := insertArgs live sc
  exact old.insertion x y w c f h room
    (admit _ _ _ _ _ (build w _ 3 (leftForm ok)) (savedLive _ _ _ (nodeLive _ _)))
    (admit _ _ _ _ _ (build w _ 4 (rightForm ok)) (savedLive _ _ _ (nodeLive _ _)))

def collection (x f : Term n) (old : ArchiveState Δ gate N p s book log vault shelf)
    (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3)))
    (live : Proof Δ (Env.live (count s) (Env.obj w)))
    (idx : Proof Δ (Inputs.inRange (Env.obj w) a))
    (sc : Proof Δ (fitsAt (inc (inc (size (Env.obj w)))) c)) :
    let u := output N s x (.numeral 4)
    let fr := frameAt w (count s) (clock s) (pair a c) 5 5
    ArchiveState Δ gate N p (post N u x .zero) (Mixed.ledgerAt N u x book)
      (Mixed.after N u x log f fr) (snoc vault .zero) (snoc shelf .zero) :=
  old.collection x w a c f room (Env.everyIndex live a)
    (admit _ _ _ _ _ (build w _ 5 (collectForm (collectArgs live idx sc))) (savedLive _ _ _ (nodeLive _ _)))
end Scope
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
