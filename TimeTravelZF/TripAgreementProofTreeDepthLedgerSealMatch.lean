import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBinding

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

namespace Seal.Match
open Support.Check.Origin (insMatrix label)

variable {tape bound e ps : Term n}

def target (u j k N : Term n) := Travel.slot (fst u) j (Support.point N j k .zero)

def boundTo (N u i j k c ps w f : Term n) :=
  Formula.conj (target u j k N)
    (.conj (validAt (width u) i) (.conj (mem (pastDown u) (pair i j))
      (.conj (Env.live j ps) (.conj (.eq f (insMatrix c))
        (.conj (.eq (Env.obj w) (push i (push j ps))) (.eq (Env.nums w) .zero))))))

def recover (eq : Proof Δ (.eq (index u j) k)) (hit : Proof Δ (Travel.slot labels k (label c ps)))
    (h : Proof Δ (atPage labels N u i j w f)) :
    Proof Δ (boundTo N u i j k c ps w f) := by
  have data := dataEq (relabel eq hit)
  have C := Annotation.head data
  have P := Annotation.tail data
  have fresh := mapTwo .pairCode (Proof.refl (Δ := Δ) (.zero : Term n))
    (mapTwo .pairCode eq (Proof.refl (pair N (indices j))))
  have rest := Proof.conjRight (Proof.conjRight h)
  have args := Proof.conjRight (Proof.conjRight rest)
  have facts := Proof.conjRight args
  have frame := Proof.conjRight facts
  exact .conjIntro ((Proof.conjLeft h).eqTrans (mapOne .succ fresh))
    (.conjIntro (.conjLeft rest) (.conjIntro (.conjLeft (.conjRight rest))
      (.conjIntro (replaceBound (.refl _) (mapOne .succ (Env.peakMap P)) (.conjLeft args))
        (.conjIntro ((Proof.conjLeft facts).eqTrans (mapOne _ C))
          (.conjIntro ((Proof.conjLeft frame).eqTrans
            (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) P))) (.conjRight frame))))))

def extend (E : Extends labels next) (h : Proof Δ (atPage labels N u i j w f)) :
    Proof Δ (atPage next N u i j w f) := by
  have rest := Proof.conjRight (Proof.conjRight h)
  have args := Proof.conjRight (Proof.conjRight rest)
  have facts := Proof.conjRight args
  exact write (.conjLeft h) (E (.conjLeft (.conjRight h))) (.conjLeft rest)
    (.conjLeft (.conjRight rest)) (.conjLeft args) (.conjLeft facts)
    (.conjLeft (.conjRight facts)) (.conjRight (.conjRight facts))

def member (e : Term n) := fst (snd (rhs e))
def pivot (e : Term n) := fst (snd (snd (rhs e)))
def markDot (s e : Term n) := point s (fst (rhs e))

/-- The copied pivot's index is allowed to change. Its stamp is fixed by
the mark history and the physical equality at the receiver's target. -/
def identify (board : Proof Δ (Color.Checked.state s))
    (guard : Proof Δ (check s tape bound x y e))
    (page : Proof Δ (Travel.slot (fst s) (Records.tick s e) u))
    (frozen : Proof Δ (atPage labels N u (member e) (pivot e) w f))
    (key : Proof Δ (Travel.slot (dots s) y (Support.point N y k .zero)))
    (hit : Proof Δ (Travel.slot labels k (label c ps))) :
    Proof Δ (boundTo N u (member e) (pivot e) k c ps w f) := by
  have loc₀ := readLoc (Proof.conjLeft (Proof.conjRight guard))
  have images₀ := Proof.conjLeft (Proof.conjRight (Proof.conjRight guard))
  have live := Proof.conjRight images₀
  have edge := Proof.conjRight live
  have pic := Color.Picture.get (Proof.conjRight (Proof.conjLeft (Proof.conjLeft board))) loc₀.mark
  have eq := Color.Picture.pivotTime (Color.Checked.coherentAt board) pic page
    (Proof.conjLeft frozen) (Proof.conjLeft live) key (Proof.conjRight (Proof.conjRight edge))
  exact recover ((stampAt _ _ _).symmEq.eqTrans (eq.eqTrans (stampAt _ _ _))) hit frozen

end Seal.Match
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
