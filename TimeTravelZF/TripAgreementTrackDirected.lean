import TimeTravelZF.TripAgreementTrackPaidHead

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Track
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Inputs.Archive.Links.Cert.Vault.Special
open Inputs.Archive.Links.Cert.Vault.Special.Support (clock)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check (header)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check.Origin
open Funding (required)
variable {log book vault shelf labels key : Term n}

open Exit Reindex Lowering Placement Funding Annotation
namespace Batch
variable {ctx xs ann refs ms tag : Term n}

structure Directed (s t : Term n) where
  edge : ∀ {Γ : List (Formula n)} {i j : Term n}, Proof Γ (boundedSame s i j) → Proof Γ (boundedSame t i j)

def Directed.symmetric (D : Directed s t) : ObjectWalk.Joint.Extension s t where
  edge := by
    intro Γ i j h
    have L := Proof.conjLeft h
    have R := Proof.conjLeft (Proof.conjRight h)
    have B := Proof.conjRight (Proof.conjRight h)
    have lr := D.edge (i := i) (j := j) (.conjIntro L (.conjIntro R (.conjLeft B)))
    have rl := D.edge (i := j) (j := i) (.conjIntro R (.conjIntro L (.conjRight B)))
    exact .conjIntro (.conjLeft lr) (.conjIntro (.conjLeft (.conjRight lr))
      (.conjIntro (.conjRight (.conjRight lr)) (.conjRight (.conjRight rl))))

def Directed.one (D : Directed s t) (old : Proof Δ (linked s u a v i x y)) :
    Proof Δ (linked t u a v i x y) :=
  .conjIntro (.conjLeft old) (.conjIntro (.conjLeft (.conjRight old))
    (.conjIntro (.conjLeft (.conjRight (.conjRight old)))
      (D.edge (.conjRight (.conjRight (.conjRight old))))))

def Directed.rows (D : Directed s t) (old : Proof Δ (Rows.pending s u a v g x y)) :
    Proof Δ (Rows.pending t u a v g x y) := by
  refine Inputs.build (.conjLeft old) (.conjLeft (.conjRight old)) (.impIntro ?_)
  exact Rows.encode (D.one (Rows.decode (atRow (PRA.under _ old) assumeEq)))

def Directed.ready (D : Directed s t) (old : Proof Δ (ObjectWalk.Mixed.ready s r h x m)) :
    Proof Δ (ObjectWalk.Mixed.ready t r h x m) :=
  .conjIntro (.conjIntro (D.rows (.conjLeft (.conjLeft old))) (.conjRight (.conjLeft old))) (.conjRight old)

def sameView (s t u : Term n) : Directed (view s u) (view t u) where
  edge := fun h => transferSame ((Archive.points t u).eqTrans (Archive.points s u).symmEq)
    ((Archive.graphEq t u).eqTrans (Archive.graphEq s u).symmEq) h

def thaw (s a d u v j z : Term n) : Directed (view s u) (result s a d u v j z) where
  edge := by
    intro Γ x y h
    have e := mapOne Lists.size (Archive.points (Δ := Γ) s u)
    have L := replaceBound e (.refl _) (Proof.conjLeft h)
    have R := replaceBound e (.refl _) (Proof.conjLeft (Proof.conjRight h))
    have hit := changeMem (Archive.graphEq s u).symmEq (Proof.conjRight (Proof.conjRight h))
    have len := (countTrip (Δ := Γ) s a d u v j z).symmEq
    exact .conjIntro (replaceBound len (.refl _) (oldBound s L))
      (.conjIntro (replaceBound len (.refl _) (oldBound s R)) (keepSame _ _ _ _ _ _ L R hit))

def savePage (N s g out : Term n) : Directed s (view out (Exit.page N s g)) where
  edge := by
    intro Γ i j h
    let x := index s g
    let k := Birth.lengthTwo (n := n) .zero
    have mid := runSame growIns k (beginIns N s x k)
      (transferSame (prepareDots N s x k) (prepareSame N s x k) h)
    have start := runSame growLoop .zero (loopZero N (Birth.mid N s x k)) mid
    exact transferSame (s := Birth.roof N (Exit.start N s g)) (Archive.points _ _)
      (Archive.graphEq _ _) (bornSame _ _ start)
end Batch
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
