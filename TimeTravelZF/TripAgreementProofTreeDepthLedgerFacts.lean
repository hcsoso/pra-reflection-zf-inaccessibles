import TimeTravelZF.TripAgreementProofTreeDepthLedgerRebind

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

namespace Facts
open Library.Partial.Walk (code)
open Cert.Vault.Correspondence (agreement)

def level (w f : Term n) := tl (tl (code w f))
def pt (w i : Term n) := Env.get (Env.obj w) i
def live (s i : Term n) := validAt (count s) i
def membership (labels s i j x : Term n) := Formula.conj (live s j) (Member.valid labels s i j x)
def ceiling (s i : Term n) := Formula.conj (live s i) (.eq (flagAt s i) .one)
def supply (labels s i : Term n) := Formula.conj (live s i) (tagged labels s i bank)
def ordinary (labels s w f x : Term n) :=
  Formula.conj (.imp (.eq (hd f) (.numeral 1))
    (membership labels s (pt w (lhs f)) (pt w (rhs f)) x))
    (.conj (.imp (.eq (hd f) (.numeral 3)) (ceiling s (pt w (tl f))))
      (.conj (.imp (.eq (hd f) (.numeral 4)) (supply labels s (pt w (tl f))))
        (.imp (.eq (hd f) (.numeral 5))
          (Subject.valid labels s (pt w (rhs f)) x (level w f)))))

def equalPoints (s i j : Term n) :=
  Formula.conj (live s i) (.conj (live s j) (related s i s j))

def entry (labels s w f x : Term n) :=
  Formula.conj (.imp (.eq (hd f) (.numeral 0)) (equalPoints s (pt w (lhs f)) (pt w (rhs f))))
    (ordinary labels s w f x)

def transportEq {dst : Term n} (left : Proof Δ (related s i dst a))
    (right : Proof Δ (related s j dst b)) (l : Proof Δ (live dst a)) (r : Proof Δ (live dst b))
    (old : Proof Δ (equalPoints s i j)) : Proof Δ (equalPoints dst a b) :=
  .conjIntro l (.conjIntro r (transitive (reverse left)
    (transitive (.conjRight (.conjRight old)) right)))

def rowLevel (w : Term n) (a : Num) (i : Nat) :
    Proof Δ (.eq (level w (val (form (.row a i)))) (Truth.value w a)) := by
  have e := (Library.Partial.Walk.codeEq (Δ := Δ) w (.row a i)).eqTrans
    (mapTwo .nodeCode (.refl _) (Library.Partial.known w a))
  exact (tailEqOf ((tailEqOf e).eqTrans (tailEq _ _))).eqTrans (tailEq _ _)

def compareAtoms (cmp : Proof Δ (ObjectWalk.compare f g s w v)) :
    Proof Δ (ObjectWalk.atoms f g f (ObjectWalk.world f s w v)) :=
  .conjLeft (.conjRight (.conjRight (ObjectWalk.expose cmp)))

def pairPoints {idx : Nat} (lo : idx ≤ 2) (cmp : Proof Δ (ObjectWalk.compare f g s w v))
    (tag : Proof Δ (.eq (hd f) (.numeral idx))) :
    Proof Δ (.conj (agrees s (Env.get w (lhs f)) (Env.get v (lhs g)))
      (agrees s (Env.get w (rhs f)) (Env.get v (rhs g)))) := by
  have h := Proof.impElim (Proof.conjLeft (compareAtoms cmp))
    (replaceBound (.refl _) tag.symmEq (Raise.numeralLe _ _ lo))
  have C := ObjectWalk.start (Δ := Δ) s f w v
  exact .conjIntro (ObjectWalk.atZero (C.take (.conjLeft h))) (ObjectWalk.atZero (C.take (.conjRight h)))

def single {m : Nat} (lo : 3 ≤ m) (hi : m ≤ 4)
    (cmp : Proof Δ (ObjectWalk.compare f g s w v))
    (tag : Proof Δ (.eq (hd f) (.numeral m))) :
    Proof Δ (agrees s (Env.get w (tl f)) (Env.get v (tl g))) := by
  have a := Proof.conjLeft (Proof.conjRight (compareAtoms cmp))
  have h := Proof.impElim (.impElim a (replaceBound tag.symmEq (.refl _) (Raise.numeralLe _ _ lo)))
    (replaceBound (.refl _) tag.symmEq (Raise.numeralLe _ _ hi))
  exact ObjectWalk.atZero ((ObjectWalk.start _ _ _ _).take h)

def rowPoint (cmp : Proof Δ (ObjectWalk.compare f g s w v))
    (tag : Proof Δ (.eq (hd f) (.numeral 5))) :
    Proof Δ (agrees s (Env.get w (rhs f)) (Env.get v (rhs g))) :=
  ObjectWalk.atZero ((ObjectWalk.start _ _ _ _).take
    (.impElim (.conjRight (.conjRight (compareAtoms cmp))) tag))

end Facts

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
