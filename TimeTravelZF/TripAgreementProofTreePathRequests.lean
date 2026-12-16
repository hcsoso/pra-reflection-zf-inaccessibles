import TimeTravelZF.TripAgreementProofTreePathBranch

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
namespace Path
open PairRange

open Annotation (origin)
open Cert (sent)
variable {l₁ l₂ r₁ r₂ : Term n}

def lookupAt (e : Proof Δ (.eq (request branch p r) (pack t v f x c h m y g))) (i : Term n) :
    Proof Δ (.eq (request branch (push i p) r) (descend i t v f x c h m y g)) :=
  (atChild branch i p r).eqTrans (branchEq i e)

def splitAt (e : Proof Δ (.eq (request branch p r)
    (pack t v (joinCode 9 l₁ l₂) x c h m y (joinCode 9 r₁ r₂)))) (i : Term n) :
    Proof Δ (.eq (request branch (push i p) r)
      (pick i (leftReq t v (joinCode 9 l₁ l₂) x c h m y (joinCode 9 r₁ r₂))
        (rightReq t v (joinCode 9 l₁ l₂) x c h m y (joinCode 9 r₁ r₂)))) :=
  (lookupAt e i).eqTrans (yes (headEq _ _) _ _)

def relabelPack {j k : Term n} (ef : Proof Δ (.eq f j)) (eg : Proof Δ (.eq g k))
    (t v x c h m y : Term n) :
    Proof Δ (.eq (pack t v f x c h m y g) (pack t v j x c h m y k)) :=
  mapTwo .pairCode (.refl _) (mapTwo .pairCode (mapTwo .pairCode ef (.refl _))
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) eg))))

def toLeft (e : Proof Δ (.eq (request branch p r)
    (pack t v (joinCode 9 l₁ l₂) x c h m y (joinCode 9 r₁ r₂)))) :
    Proof Δ (.eq (request branch (push .zero p) r)
      (pack t v l₁ (lhs x) (lhs c) h m y r₁)) :=
  ((splitAt e .zero).eqTrans (zeroBranch _ _)).eqTrans
    (relabelPack (ObjectWalk.leftEq _ _) (ObjectWalk.leftEq _ _) _ _ _ _ _ _ _)

def toRight (e : Proof Δ (.eq (request branch p r)
    (pack t v (joinCode 9 l₁ l₂) x c h m y (joinCode 9 r₁ r₂)))) :
    Proof Δ (.eq (request branch (push .one p) r)
      (pack t v l₂ (rhs x) (rhs c) h m y r₂)) :=
  ((splitAt e .one).eqTrans (succBranch .zero _ _)).eqTrans
    (relabelPack (ObjectWalk.rightEq _ _) (ObjectWalk.rightEq _ _) _ _ _ _ _ _ _)

/-- An object witness is read from the transmitted physical proof.
The source table retains the original object at the new image slot. -/
def toObject (e : Proof Δ (.eq (request branch p r)
    (pack t v (tagTerm 10 f) x c h m y (tagTerm 10 g)))) :
    Proof Δ (.eq (request branch (push .zero p) r)
      (pack t (Env.extended false v (lhs (sent (origin t) x))) f (rhs x) (lhs c)
        (push .zero h) (push (lhs x) m) (Env.extended false y (lhs x)) g)) := by
  have tag : Proof Δ (.eq (hd (tagTerm 10 f)) (.numeral 10)) := headEq _ _
  exact (((lookupAt e .zero).eqTrans (no (miss (j := 9) tag (by decide)) _ _)).eqTrans
    (yes tag _ _)).eqTrans (relabelPack (tailEq _ _) (tailEq _ _) _ _ _ _ _ _ _)

/-- A number witness is shared by both frames. -/
def toNumber (e : Proof Δ (.eq (request branch p r)
    (pack t v (tagTerm 11 f) x c h m y (tagTerm 11 g)))) :
    Proof Δ (.eq (request branch (push .zero p) r)
      (pack t (Env.extended true v (lhs x)) f (rhs x) (lhs c)
        h m (Env.extended true y (lhs x)) g)) := by
  have tag : Proof Δ (.eq (hd (tagTerm 11 f)) (.numeral 11)) := headEq _ _
  exact (((lookupAt e .zero).eqTrans (no (miss (j := 9) tag (by decide)) _ _)).eqTrans
    (no (miss (j := 10) tag (by decide)) _ _)).eqTrans
      (relabelPack (tailEq _ _) (tailEq _ _) _ _ _ _ _ _ _)
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
