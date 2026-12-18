import TimeTravelZF.BoundaryTableNestedEnv
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace TableCopy

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Term n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Right
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
variable {ar : Term n}


def copyPin (k : Nat) (v q A B c C D : Term n) (h : Proof Δ (pinRule t u)) :
    Proof Δ (pinRule (packetNote k v q t A B c C D) u) := by
  let T := packetNote k v q t A B c C D
  have e := Proof.refl (Δ := Δ) T
  have p := Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail e)))
  have b := Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail p)))
  have left := Annotation.head b
  have frame := mapOne .leftCode (Annotation.head (Annotation.tail b))
  let Q := Formula.conj (.eq (Annotation.left t) .zero) (.eq (fst (Annotation.frame t)) .one)
  let R := Formula.conj (.eq (Annotation.left T) .zero) (.eq (fst (Annotation.frame T)) .one)
  have prior : Proof (Q :: R.neg :: Δ) Q := .logical (.premise .zero)
  have no : Proof (Q :: R.neg :: Δ) R.neg := .logical (.premise (.succ .zero))
  exact .impIntro (.impElim (PRA.under _ h) (.impIntro (.impElim no (.conjIntro
    ((PRA.under Q (PRA.under R.neg left)).eqTrans (.conjLeft prior))
    ((PRA.under Q (PRA.under R.neg frame)).eqTrans (.conjRight prior))))))

def moveCaller (v a d pivot h z : Term n)
    (old : Proof Δ (ByTable.caller N table (snapshot k p b) log (sourceF r) x t r w m g y (Env.obj y)))
    (info : Proof Δ (evidence k N p b bound t r u l A B c C D))
    (room : Proof Δ (Internal.lower (Merge.cap (Travel.fields a d pivot h z)) (.unary .succ (required (sourceF r))))) :
    let q := Travel.fields a d pivot h z
    let dst := Merge.output k v b q
    let note := packetNote k v q t A B c C D
    Proof Δ (.conj (ByTable.caller N table (snapshot k p dst) log (sourceF r) (payload k v t)
      note r w (translated k v m) g (moved k v y) (Env.obj (moved k v y)))
      (evidence k N p dst bound note r u l A B (remaining c q) (translated k v C)
        (translated k v D))) := by
  let q := Travel.fields a d pivot h z
  have tail := Proof.conjRight (Proof.conjRight info)
  have link := ChoiceBatch.unpack (Proof.conjLeft tail)
  have cmp := Proof.conjRight (Proof.conjRight old)
  have eq := Cert.Vault.Frozen.codeEq (Proof.conjRight (projections (Δ := Δ) k v y)).symmEq
    (Proof.refl g)
  exact .conjIntro (.conjIntro (TableCopy.carry v link (.conjLeft old) (extendBound room (withinNext (withinSelf _))))
    (.conjIntro (.conjLeft (.conjRight old))
      (.conjIntro ((Proof.conjLeft cmp).eqTrans eq)
        (moveReceiver v a d pivot h z (.conjRight cmp)))))
    (.conjIntro (.conjLeft info) (.conjIntro (.conjLeft (.conjRight info))
      (.conjIntro (encodedRegistration _ _ _ _ _ _ _ _ (link.copyRight v q))
        (.conjIntro (copyPin k v q A B c C D (.conjLeft (.conjRight tail)))
          (Reserve.floor (.conjRight (.conjRight tail)) room)))))

def renew (k : Nat) (v q t r m u l A B c C D : Term n) :=
  record (packet (packetNote k v q t A B c C D) r (translated k v m))
    u l A B (remaining c q) (translated k v C) (translated k v D)

def update (k : Nat) (v q z : Term n) :=
  renew k v q (noteAt (fst z)) (refAt (fst z)) (images (fst z))
    (fst (fst (snd z))) (fst (snd (fst (snd z)))) (snd (snd (fst (snd z))))
    (fst (fst (snd (snd z)))) (snd (fst (snd (snd z))))
    (fst (snd (snd (snd z)))) (snd (snd (snd (snd z))))

def copyDenialInPRA (v a d pivot h z : Term n)
    (old : Proof Δ (archived k N table p b log bound y (Exit.neg g) x c))
    (room : Proof Δ (Internal.lower (Merge.cap (Travel.fields a d pivot h z))
      (.unary .succ (required (sourceF (refAt (fst (Cert.pointer c)))))))) :
    let q := Travel.fields a d pivot h z
    let t := noteAt (fst (Cert.pointer c))
    let val := payload k v t
    Proof Δ (archived k N table p (Merge.output k v b q) log bound (moved k v y) (Exit.neg g) val
      (TreeScan.node (Cert.header (Exit.neg g) val (moved k v y) (update k v q (Cert.pointer c)))
        .zero .zero)) := by
  have recov := denial old
  have info := Proof.impElim (Proof.conjRight (Nested.take (Parametric.active old)))
    (headEq (.numeral 8) g)
  have next := moveCaller v a d pivot h z (Proof.conjLeft recov) info room
  exact leaf (.conjLeft next) (.conjRight next)

end Right
end Nested

end TableCopy
end OrdinaryCall
end Birth
end Opening
end Physical
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
