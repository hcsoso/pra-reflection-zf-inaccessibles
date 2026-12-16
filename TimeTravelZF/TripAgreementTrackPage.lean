import TimeTravelZF.TripAgreementTrackDirected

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

def keepCaller (live : Archive.Link N s b) (D : Directed s b) (E : Directed (rise s) (rise b))
    (old : Proof Δ (caller N p s log f x t r w m g y q)) :
    Proof Δ (caller N p b log f x t r w m g y q) := by
  have C := Track.read (Proof.conjLeft old)
  have A := Proof.conjRight C.acc.value
  have ticket : Proof Δ (Mixed.ticket N p b f x t) :=
    .conjIntro (.conjLeft C.acc.value) (.conjIntro (.conjLeft A)
      (.conjIntro (.conjLeft (.conjRight A)) (live (.conjRight (.conjRight A)))))
  have rest := Proof.conjRight old
  have obj := Proof.conjRight (Proof.conjRight rest)
  exact .conjIntro (Track.pack ⟨⟨ticket,C.acc.index⟩,C.source,C.addr,C.frame,D.ready C.rows⟩)
    (.conjIntro (.conjLeft rest) (.conjIntro (.conjLeft (.conjRight rest))
      (.conjIntro (ObjectWalk.Joint.preserve E.symmetric (.conjLeft obj)) (.conjRight obj))))

def keepRows (live : Archive.Link N s b) (D : Directed s b) (E : Directed (rise s) (rise b))
    (old : Proof Δ (allRows N p s log y q ctx xs ann refs ms)) :
    Proof Δ (allRows N p b log y q ctx xs ann refs ms) :=
  advance (fun h => keepCaller live D E h) old

def saveRows (g : Term n) (old : Proof Δ (allRows N p s log y q ctx xs ann refs ms)) :
    Proof Δ (allRows N p (view (Exit.dst N s g) (Exit.page N s g)) log y q ctx xs ann refs ms) := by
  refine keepRows (Archive.capture _ _ _) (savePage _ _ _ _) ?_ old
  rw [Cert.riseView,Cert.risePage]
  exact savePage _ _ _ _

def drawSaved (x k : Term n)
    (old : Proof Δ (allRows N p (view s u) log y q ctx xs ann refs ms)) :
    Proof Δ (allRows N p (view (output N s x k) u) log y q ctx xs ann refs ms) := by
  refine keepRows (Archive.draw _ _ _ _ _) (sameView _ _ _) ?_ old
  rw [Cert.riseView,Cert.riseView]
  exact sameView _ _ _

def tripSaved (a d b v j z : Term n)
    (old : Proof Δ (allRows N p (view s u) log y q ctx xs ann refs ms)) :
    Proof Δ (allRows N p (view (result s a d b v j z) u) log y q ctx xs ann refs ms) := by
  refine keepRows (Archive.trip _ _ _ _ _ _ _ _ _) (sameView _ _ _) ?_ old
  rw [Cert.riseView,Cert.riseView]
  exact sameView _ _ _

def restoreRows (a d v j z : Term n)
    (old : Proof Δ (allRows N p (view s u) log y q ctx xs ann refs ms)) :
    Proof Δ (allRows N p (result s a d u v j z) log y q ctx xs ann refs ms) := by
  refine keepRows (Archive.resume _ _ _ _ _ _ _ _) (thaw _ _ _ _ _ _ _) ?_ old
  rw [Cert.riseView,Cert.riseResult]
  exact thaw _ _ _ _ _ _ _
end Batch
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
