import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPreserve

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

namespace Seal
variable {tape bound e yes : Term n}
variable {dst more limit : Term n}

def reroute (board : Proof Δ (Color.coherent s)) (phys : Proof Δ (Floyd.physical s))
    (l : Proof Δ (agrees s i a)) (r : Proof Δ (agrees s j b)) (eq : Proof Δ (.eq x y))
    (h : Proof Δ (requiredAt labels tape bound s i j x)) :
    Proof Δ (requiredAt labels tape bound s a b y) := by
  have rel := Color.agree board r
  refine mapAt (.conjLeft rel) (mapTwo getDefault (.refl _) (.conjRight rel)) h ?_
  intro A B old
  exact rebind (PRA.under A (PRA.under B phys))
    (Physical.forward (PRA.under A (PRA.under B l))) (Physical.forward (PRA.under A (PRA.under B r)))
    (PRA.under A (PRA.under B eq)) old

def transfer (board : Proof Δ (Color.coherent s)) (phys : Proof Δ (Floyd.physical s))
    (cmp : Proof Δ (ObjectWalk.compare f g s (Env.obj w) (Env.obj v))) (eq : Proof Δ (.eq x y))
    (h : Proof Δ (entry labels tape bound s w f x)) : Proof Δ (entry labels tape bound s v g y) := by
  let P := Formula.eq (hd g) .one
  have tag := (PRA.under P (Proof.conjLeft (ObjectWalk.expose cmp))).eqTrans assumeEq
  have pts := Facts.pairPoints (idx := 1) (by decide) (PRA.under P cmp) tag
  exact .impIntro (reroute (PRA.under P board) (PRA.under P phys) (.conjLeft pts) (.conjRight pts)
    (PRA.under P eq) (.impElim (PRA.under P h) tag))

def paste (a b u v k z : Term n) (pos : Proof Δ (validAt (count s) j))
    (h : Proof Δ (requiredAt labels tape bound s i j x)) :
    Proof Δ (requiredAt labels tape bound (result s a b u v k z) (plus (width u) i)
      (plus (width u) j) (.binary sendCode x (width u))) := by
  have rel := Ledger.trip a b u v k z pos
  exact mapAt (.conjLeft rel) (mapTwo getDefault (.refl _) (.conjRight rel)) h
    (fun old => copyCheck _ _ _ _ _ _ old)

def receive (old : Proof Δ (Color.Checked.state s)) (dst : Proof Δ (Color.coherent (Mixed.boardFor s t)))
    (r : Proof Δ (ObjectWalk.Nested.route s t h (Env.obj v) q (Env.obj w) f g))
    (e : Proof Δ (.eq (.binary sendCode x (width (Annotation.page t))) y))
    (facts : Proof Δ (Facts.entry labels s w g x)) (ok : Proof Δ (entry labels tape bound s w g x)) :
    Proof Δ (entry labels tape bound (Mixed.boardFor s t) v f y) := by
  have head := Proof.conjLeft (ObjectWalk.expose (Proof.conjLeft (Proof.conjRight r)))
  let P := Formula.eq (hd f) .one
  have tag : Proof (P :: Δ) P := assumeEq
  have prev := (PRA.under P head.symmEq).eqTrans tag
  have pos := Proof.conjLeft (Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight facts))) prev)
  have pts := Facts.routePair (idx := 1) (by decide) (PRA.under P old) (PRA.under P r) tag
  have shift := paste (Annotation.keyData t) (Annotation.markData t) (Annotation.page t)
    (Annotation.pivot t) (Annotation.origin t) (Annotation.markDot t) pos (.impElim (PRA.under P ok) prev)
  exact .impIntro (reroute (PRA.under P dst) (Floyd.tripPhysical _ _ _ _ _ _ _)
    (Physical.flip (.conjLeft pts)) (Physical.flip (.conjRight pts)) (PRA.under P e) shift)

def reframe (eq : Proof Δ (Context.equalEnv w y)) (h : Proof Δ (entry labels tape bound s y f x)) :
    Proof Δ (entry labels tape bound s w f x) := by
  let P := Formula.eq (hd f) .one
  have left := mapTwo getDefault (Proof.conjLeft eq).symmEq (Proof.refl (lhs f))
  have right := mapTwo getDefault (Proof.conjLeft eq).symmEq (Proof.refl (rhs f))
  have pt := mapTwo getDefault (Proof.refl (dots s)) right
  have flag := mapOne .leftCode pt
  have name := mapTwo getDefault (Proof.refl labels) (mapOne .leftCode (mapOne .rightCode pt))
  refine .impIntro (mapAt (PRA.under P flag) (PRA.under P name) (.impElim (PRA.under P h) assumeEq) ?_)
  intro A B data
  exact reindex (PRA.under A (PRA.under B (PRA.under P left)))
    (PRA.under A (PRA.under B (PRA.under P right))) (.refl _) data

end Seal
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
