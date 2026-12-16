import TimeTravelZF.TripAgreementTrackSelect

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

def advance {s' log' y' q' : Term n}
    (step : ∀ {Γ : List (Formula n)} {F X T R W M G : Term n},
      Proof Γ (caller N p s log F X T R W M G y q) →
      Proof Γ (caller N p s' log' F X T R W M G y' q'))
    (old : Proof Δ (allRows N p s log y q ctx xs ann refs ms)) :
    Proof Δ (allRows N p s' log' y' q' ctx xs ann refs ms) := by
  have A := Proof.conjLeft old
  refine .conjIntro (Inputs.build (.conjLeft A) (.conjLeft (.conjRight A)) (.impIntro ?_))
    (.conjRight old)
  let i := Inputs.witness (Inputs.inspect testAt) (size ctx)
    (bundle (baseAt N p s' log' y' q') ctx xs ms)
  have h := take (atRow (PRA.under (inRange ctx i) A) assumeEq)
  refine give (.impIntro ?_)
  have h1 := Proof.impElim (PRA.under (Formula.eq (hd (Env.get ctx i)) (.numeral 8)) h) assumeEq
  exact .impIntro (step (.impElim (PRA.under _ h1) assumeEq))

def drawAll (a b : Term n) (old : Proof Δ (allRows N p s log y q ctx xs ann refs ms)) :
    Proof Δ (allRows N p (output N s a (.unary .succ b)) log y q ctx xs ann refs ms) :=
  advance (fun h => drawCaller a b h) old

def appendAll (a : Term n) (old : Proof Δ (allRows N p s log y q ctx xs ann refs ms)) :
    Proof Δ (allRows N p s (snoc log a) y q ctx xs ann refs ms) :=
  advance (fun h => extendCaller a h) old

variable {driver : Program 4} {gate : Program 1} {pc arg : Term n}
def stepClash (archive : Mixed.Saved Δ gate ((source driver).budget p) p s book log vault shelf)
    (old : Synced Δ driver p i h s (Reindex.child (clashAddr g ctx) pc y xs))
    (rows : Proof Δ (allRows ((source driver).budget p) p s log y q ctx xs ann refs ms))
    (memD : Proof Δ (mem ctx (neg (g))))
    (zero : Proof Δ (.eq (Annotation.left (pick ctx ann (neg (g)))) .zero))
    (hit : Proof Δ (selected ctx xs g arg)) :
    let t := pick ctx ann (neg (g))
    Synced Δ driver p (.unary .succ i) (Mixed.traceFor h t) (Mixed.boardFor s t) (Mixed.nextFor t (arg)) :=
  runClash archive old (selectedCall rows memD zero) hit

def stepSplit (archive : Mixed.Saved Δ gate ((source driver).budget p) p s book log vault shelf)
    (old : Synced Δ driver p i h s (Reindex.child (TreeScan.terminal g a ctx) pc y xs))
    (rows : Proof Δ (allRows ((source driver).budget p) p s log y q ctx xs ann refs ms))
    (memD : Proof Δ (mem ctx (neg (joinF g a))))
    (zero : Proof Δ (.eq (Annotation.left (pick ctx ann (neg (joinF g a)))) .zero)) :
    let t := pick ctx ann (neg (joinF g a))
    Synced Δ driver p (.unary .succ i) (Mixed.traceFor h t) (Mixed.boardFor s t) (Mixed.nextFor t (Vault.pairArg ctx xs g a)) :=
  runSplit archive old (selectedCall rows memD zero)

def stepInstanceAt (archive : Mixed.Saved Δ gate ((source driver).budget p) p s book log vault shelf)
    (old : Synced Δ driver p i h s (Reindex.child (unaryCell 7 (pair g b) ctx k) pc y xs))
    (rows : Proof Δ (allRows ((source driver).budget p) p s log y q ctx xs ann refs ms))
    (memD : Proof Δ (mem ctx (neg (tagTerm 10 g))))
    (zero : Proof Δ (.eq (Annotation.left (pick ctx ann (neg (tagTerm 10 g)))) .zero)) :
    let t := pick ctx ann (neg (tagTerm 10 g))
    Synced Δ driver p (.unary .succ i) (Mixed.traceFor h t) (Mixed.boardFor s t) (Mixed.nextFor t (Vault.instArg y b ctx xs k)) :=
  runInstanceAt archive old (selectedCall rows memD zero)

def stepInstanceN (archive : Mixed.Saved Δ gate ((source driver).budget p) p s book log vault shelf)
    (old : Synced Δ driver p i h s (Reindex.child (unaryCell 9 (pair g b) ctx k) pc y xs))
    (rows : Proof Δ (allRows ((source driver).budget p) p s log y q ctx xs ann refs ms))
    (memD : Proof Δ (mem ctx (neg (tagTerm 11 g))))
    (zero : Proof Δ (.eq (Annotation.left (pick ctx ann (neg (tagTerm 11 g)))) .zero)) :
    let t := pick ctx ann (neg (tagTerm 11 g))
    Synced Δ driver p (.unary .succ i) (Mixed.traceFor h t) (Mixed.boardFor s t) (Mixed.nextFor t (Vault.numArg y b ctx xs k)) :=
  runInstanceN archive old (selectedCall rows memD zero)
end Batch
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
