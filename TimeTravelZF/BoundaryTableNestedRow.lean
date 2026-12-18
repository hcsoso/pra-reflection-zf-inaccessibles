import TimeTravelZF.BoundaryTableNestedCompute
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

open Lowering
open ProofTree.Move (form proofAt)
open ProofTree.Context (owner)
open Cert (header pointer details)
open ProofTree.Path (pick gap useLeft useRight)

def charge (q f c : Term n) :=
  Formula.imp (.eq (hd f) (.numeral 8))
    (Internal.lower (Merge.cap q) (.unary .succ (required (sourceF (refAt (fst (Cert.pointer c)))))))

def activeRow (a d pivot h z v i j : Term n)
    (old : Proof Δ (archived k N table p b log bound y f x c))
    (tag : Proof Δ (.eq (hd f) (.numeral 8)))
    (room : Proof Δ (charge (Travel.fields a d pivot h z) f c)) :
    let q := Travel.fields a d pivot h z
    let dst := Merge.output k v b q
    let env := moved k v y
    Proof Δ (Inputs.row (Nested.test k) (Nested.config N table p dst (snapshot k p dst) log bound env (Env.obj env))
      f (copiedValue k v f x (Cert.pointer c) i j) (update k v q (Cert.pointer c))) := by
  have leaf := copyDenialInPRA v a d pivot h z
    (Parametric.relabel (.refl _) (Archive.tagShape tag) (.refl _) old) (.impElim room tag)
  have eq : Proof Δ (.eq (copiedValue k v f x (Cert.pointer c) i j)
      (Copy.payload k v (noteAt (fst (Cert.pointer c))))) := Path.yes tag _ _
  exact (mapTwo (Nested.test k) (mapTwo .pairCode (Archive.tagShape tag)
    (mapTwo .pairCode eq (ProofTree.packetEq _ _ _ _ _ _).symmEq)) (.refl _)).eqTrans
      (Parametric.active leaf)

def rowAt (a d pivot h z v i j : Term n)
    (old : Proof Δ (archived k N table p b log bound y f x c))
    (room : Proof Δ (charge (Travel.fields a d pivot h z) f c)) :
    let q := Travel.fields a d pivot h z
    let dst := Merge.output k v b q
    let env := moved k v y
    Proof Δ (Inputs.row (Nested.test k) (Nested.config N table p dst (snapshot k p dst) log bound env (Env.obj env))
      f (copiedValue k v f x (Cert.pointer c) i j) (update k v q (Cert.pointer c))) := by
  let P := Formula.eq (hd f) (.numeral 8)
  have hit := Nested.take (activeRow a d pivot h z v i j (PRA.under P old)
    assumeEq (PRA.under P room))
  exact Nested.give (.conjIntro (ByTable.give (.impIntro
    (.impElim (ByTable.take (.conjLeft hit)) assumeEq)))
    (.impIntro (.impElim (.conjRight hit) assumeEq)))

def pairedValue (k : Nat) (v x z a b : Term n) (tag : Proof Δ (.eq (hd f) (.numeral 9))) :
    Proof Δ (.eq (copiedValue k v f x z a b) (evidencePair (proofAt a) (proofAt b))) :=
  (Path.no (Path.miss (j := 8) tag (by decide)) _ _).eqTrans (Path.yes tag _ _)

def objectValue (k : Nat) (v x z a b : Term n) (tag : Proof Δ (.eq (hd f) (.numeral 10))) :
    Proof Δ (.eq (copiedValue k v f x z a b)
      (tagTerm 3 (pair (Merge.image k v (lhs x)) (proofAt a)))) :=
  (Path.no (Path.miss (j := 8) tag (by decide)) _ _).eqTrans
    ((Path.no (Path.miss (j := 9) tag (by decide)) _ _).eqTrans (Path.yes tag _ _))

def numberValue (k : Nat) (v x z a b : Term n) (tag : Proof Δ (.eq (hd f) (.numeral 11))) :
    Proof Δ (.eq (copiedValue k v f x z a b) (tagTerm 4 (pair (lhs x) (proofAt a)))) :=
  (Path.no (Path.miss (j := 8) tag (by decide)) _ _).eqTrans
    ((Path.no (Path.miss (j := 9) tag (by decide)) _ _).eqTrans
    ((Path.no (Path.miss (j := 10) tag (by decide)) _ _).eqTrans (Path.yes tag _ _)))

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
