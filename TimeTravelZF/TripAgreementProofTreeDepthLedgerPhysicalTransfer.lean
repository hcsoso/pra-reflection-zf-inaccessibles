import TimeTravelZF.TripAgreementProofTreeDepthLedgerFloydSeed

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Physical

def entry (s f i j : Term n) :=
  Formula.conj (.imp (.eq (hd f) (.numeral 0)) (boundedSame s i j))
    (.conj (.imp (.eq (hd f) (.numeral 1)) (boundedEdge s i j))
      (.imp (.eq (hd f) (.numeral 2)) (boundedEdge s i j)))

def atFrame (s w f : Term n) := entry s f (Facts.pt w (lhs f)) (Facts.pt w (rhs f))

def forward (h : Proof Δ (agrees s i j)) : Proof Δ (boundedSame s i j) :=
  .conjIntro (.conjLeft h) (.conjIntro (.conjLeft (.conjRight h))
    (.conjLeft (.conjRight (.conjRight h))))

def backward (h : Proof Δ (agrees s i j)) : Proof Δ (boundedSame s j i) :=
  .conjIntro (.conjLeft (.conjRight h)) (.conjIntro (.conjLeft h)
    (.conjRight (.conjRight (.conjRight h))))

def swapSame (ok : Proof Δ (Floyd.physical s)) (l : Proof Δ (agrees s i a))
    (r : Proof Δ (agrees s j b)) (h : Proof Δ (boundedSame s i j)) :
    Proof Δ (boundedSame s a b) :=
  Floyd.sameTrans (.conjLeft ok) (backward l) (Floyd.sameTrans (.conjLeft ok) h (forward r))

def swapOrder (ok : Proof Δ (Floyd.physical s)) (l : Proof Δ (agrees s i a))
    (r : Proof Δ (agrees s j b)) (h : Proof Δ (boundedEdge s i j)) :
    Proof Δ (boundedEdge s a b) :=
  Floyd.transportOrder ok h (forward l) (forward r)

def saveSame (t a d v k z : Term n) (h : Proof Δ (boundedSame s i j)) :
    Proof Δ (boundedSame (result t a d (snd s) v k z) i j) := by
  have l := Proof.conjLeft h
  have r := Proof.conjLeft (Proof.conjRight h)
  have e := (countTrip (Δ := Δ) t a d (snd s) v k z).symmEq
  exact .conjIntro (replaceBound e (.refl _) (oldBound t l))
    (.conjIntro (replaceBound e (.refl _) (oldBound t r))
      (keepSame _ _ _ _ _ _ l r (.conjRight (.conjRight h))))

def saveOrder (t a d v k z : Term n) (h : Proof Δ (boundedEdge s i j)) :
    Proof Δ (boundedEdge (result t a d (snd s) v k z) i j) := by
  have l := oldBound t (Proof.conjLeft h)
  have r := oldBound t (Proof.conjLeft (Proof.conjRight h))
  have e := (countTrip (Δ := Δ) t a d (snd s) v k z).symmEq
  exact .conjIntro (replaceBound e (.refl _) l) (.conjIntro (replaceBound e (.refl _) r)
    (pasteEdge a d v k l r (catLeft _ (catLeft _ (.conjRight (.conjRight h))))))

def shiftSame (a d u v k z : Term n) (h : Proof Δ (boundedSame s i j)) :
    Proof Δ (boundedSame (result s a d u v k z) (plus (width u) i) (plus (width u) j)) := by
  have l := Proof.conjLeft h
  have r := Proof.conjLeft (Proof.conjRight h)
  have e := (countTrip (Δ := Δ) s a d u v k z).symmEq
  exact .conjIntro (replaceBound e (.refl _) (offset _ l))
    (.conjIntro (replaceBound e (.refl _) (offset _ r))
      (carrySame _ _ _ _ _ _ l r (.conjRight (.conjRight h))))

def liftEntry {dst : Term n}
    (eq : ∀ {Γ : List (Formula n)}, Proof Γ (boundedSame s i j) → Proof Γ (boundedSame dst x y))
    (lt : ∀ {Γ : List (Formula n)}, Proof Γ (boundedEdge s i j) → Proof Γ (boundedEdge dst x y))
    (h : Proof Δ (entry s f i j)) : Proof Δ (entry dst f x y) :=
  .conjIntro (.impIntro (eq (.impElim (PRA.under _ (.conjLeft h)) assumeEq)))
    (.conjIntro (.impIntro (lt (.impElim (PRA.under _ (.conjLeft (.conjRight h))) assumeEq)))
      (.impIntro (lt (.impElim (PRA.under _ (.conjRight (.conjRight h))) assumeEq))))

def draw (N x k : Term n) (h : Proof Δ (entry s f i j)) :
    Proof Δ (entry (output N s x k) f i j) :=
  liftEntry (drawSame N x k) (Birth.stable N x k) h

def restore (t a d v k z : Term n) (h : Proof Δ (entry s f i j)) :
    Proof Δ (entry (result t a d (snd s) v k z) f i j) :=
  liftEntry (saveSame t a d v k z) (saveOrder t a d v k z) h

def carry (a d u v k z : Term n) (h : Proof Δ (entry s f i j)) :
    Proof Δ (entry (result s a d u v k z) f (plus (width u) i) (plus (width u) j)) :=
  liftEntry (shiftSame a d u v k z) (shiftedEdge a d u v k z) h

def transfer (ok : Proof Δ (Floyd.physical s))
    (cmp : Proof Δ (ObjectWalk.compare f g s (Env.obj w) (Env.obj v)))
    (h : Proof Δ (atFrame s w f)) : Proof Δ (atFrame s v g) := by
  have head := Proof.conjLeft (ObjectWalk.expose cmp)
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))
  · let P := Formula.eq (hd g) (.numeral 0)
    have tag := (PRA.under P head).eqTrans assumeEq
    have pts := Facts.pairPoints (idx := 0) (by decide) (PRA.under P cmp) tag
    exact swapSame (PRA.under P ok) (.conjLeft pts) (.conjRight pts)
      (.impElim (PRA.under P (.conjLeft h)) tag)
  · let P := Formula.eq (hd g) (.numeral 1)
    have tag := (PRA.under P head).eqTrans assumeEq
    have pts := Facts.pairPoints (idx := 1) (by decide) (PRA.under P cmp) tag
    exact swapOrder (PRA.under P ok) (.conjLeft pts) (.conjRight pts)
      (.impElim (PRA.under P (.conjLeft (.conjRight h))) tag)
  · let P := Formula.eq (hd g) (.numeral 2)
    have tag := (PRA.under P head).eqTrans assumeEq
    have pts := Facts.pairPoints (idx := 2) (by decide) (PRA.under P cmp) tag
    exact swapOrder (PRA.under P ok) (.conjLeft pts) (.conjRight pts)
      (.impElim (PRA.under P (.conjRight (.conjRight h))) tag)

def flip (h : Proof Δ (agrees s i j)) : Proof Δ (agrees s j i) :=
  .conjIntro (.conjLeft (.conjRight h)) (.conjIntro (.conjLeft h)
    (.conjIntro (.conjRight (.conjRight (.conjRight h))) (.conjLeft (.conjRight (.conjRight h)))))

def receive (old : Proof Δ (Color.Checked.state s))
    (r : Proof Δ (ObjectWalk.Nested.route s t h (Env.obj v) q (Env.obj w) f g))
    (e : Proof Δ (atFrame s w g)) : Proof Δ (atFrame (Mixed.boardFor s t) v f) := by
  have head := Proof.conjLeft (ObjectWalk.expose (Proof.conjLeft (Proof.conjRight r)))
  have fresh := carry (Annotation.keyData t) (Annotation.markData t) (Annotation.page t)
    (Annotation.pivot t) (Annotation.origin t) (Annotation.markDot t) e
  have ok : Proof Δ (Floyd.physical (Mixed.boardFor s t)) := Floyd.tripPhysical _ _ _ _ _ _ _
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))
  · let P := Formula.eq (hd f) (.numeral 0)
    have pts := Facts.routePair (idx := 0) (by decide) (PRA.under P old) (PRA.under P r) assumeEq
    exact swapSame (PRA.under P ok) (flip (.conjLeft pts)) (flip (.conjRight pts))
      (.impElim (PRA.under P (.conjLeft fresh)) ((PRA.under P head.symmEq).eqTrans assumeEq))
  · let P := Formula.eq (hd f) (.numeral 1)
    have pts := Facts.routePair (idx := 1) (by decide) (PRA.under P old) (PRA.under P r) assumeEq
    exact swapOrder (PRA.under P ok) (flip (.conjLeft pts)) (flip (.conjRight pts))
      (.impElim (PRA.under P (.conjLeft (.conjRight fresh))) ((PRA.under P head.symmEq).eqTrans assumeEq))
  · let P := Formula.eq (hd f) (.numeral 2)
    have pts := Facts.routePair (idx := 2) (by decide) (PRA.under P old) (PRA.under P r) assumeEq
    exact swapOrder (PRA.under P ok) (flip (.conjLeft pts)) (flip (.conjRight pts))
      (.impElim (PRA.under P (.conjRight (.conjRight fresh))) ((PRA.under P head.symmEq).eqTrans assumeEq))

def reindex (l : Proof Δ (.eq i a)) (r : Proof Δ (.eq j b))
    (h : Proof Δ (entry s f i j)) : Proof Δ (entry s f a b) := by
  have el := mapOne .succ l
  have er := mapOne .succ r
  have ep := mapTwo .pairCode l.symmEq r.symmEq
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))
  · let P := Formula.eq (hd f) (.numeral 0)
    have edge := Proof.impElim (PRA.under P (.conjLeft h)) assumeEq
    exact .conjIntro (replaceBound (.refl _) (PRA.under P el) (.conjLeft edge))
      (.conjIntro (replaceBound (.refl _) (PRA.under P er) (.conjLeft (.conjRight edge)))
        ((mapTwo Lists.member (.refl _) (PRA.under P ep)).eqTrans (.conjRight (.conjRight edge))))
  · let P := Formula.eq (hd f) (.numeral 1)
    have edge := Proof.impElim (PRA.under P (.conjLeft (.conjRight h))) assumeEq
    exact .conjIntro (replaceBound (.refl _) (PRA.under P el) (.conjLeft edge))
      (.conjIntro (replaceBound (.refl _) (PRA.under P er) (.conjLeft (.conjRight edge)))
        ((mapTwo Lists.member (.refl _) (PRA.under P ep)).eqTrans (.conjRight (.conjRight edge))))
  · let P := Formula.eq (hd f) (.numeral 2)
    have edge := Proof.impElim (PRA.under P (.conjRight (.conjRight h))) assumeEq
    exact .conjIntro (replaceBound (.refl _) (PRA.under P el) (.conjLeft edge))
      (.conjIntro (replaceBound (.refl _) (PRA.under P er) (.conjLeft (.conjRight edge)))
        ((mapTwo Lists.member (.refl _) (PRA.under P ep)).eqTrans (.conjRight (.conjRight edge))))

def rebind (e : Proof Δ (Context.equalEnv w y)) (h : Proof Δ (atFrame s y f)) :
    Proof Δ (atFrame s w f) :=
  reindex (mapTwo getDefault (Proof.conjLeft e).symmEq (.refl _))
    (mapTwo getDefault (Proof.conjLeft e).symmEq (.refl _)) h

def insertion (h : Proof Δ (entry s (tagTerm 2 f) i j))
    (top : Proof Δ (Facts.ceiling s j)) : TriggerDraw.Above Δ s i j (point s j) :=
  TriggerDraw.fromOrder (.impElim (.conjRight (.conjRight h)) (headEq _ _)) top

end Physical

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
