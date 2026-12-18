import TimeTravelZF.BoundaryTableNestedEvidence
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

open ProofTree (inactive rebuild)
open Lowering

def tree (k : Nat) (N table p v s log bound y f x c : Term n) :=
  Parametric.valid (test k) N (world table p v) s (pair log bound) y f x c

def positive {i : Nat} (ne : i ≠ 8) :
    Proof Δ (Inputs.row (test k) (config N table p v s log bound y (Env.obj y)) (tagTerm i f) x z) :=
  give (.conjIntro (ByTable.positive ne) (inactive ne))

def leaf (ok : Proof Δ (ByTable.caller N table s log f x t r w m g y (Env.obj y)))
    (link : Proof Δ (evidence k N p v bound t r u l A B c C D)) :
    let z := record (packet t r m) u l A B c C D
    Proof Δ (tree k N table p v s log bound y (Exit.neg g) x
      (TreeScan.node (Cert.header (Exit.neg g) x y z) .zero .zero)) := by
  let z := record (packet t r m) u l A B c C D
  have proj : Proof Δ (.eq (fst z) (packet t r m)) := pairFields.left _ _
  have val := ByTable.packetRow ok
  have row : Proof Δ (Inputs.row ByTable.testAt (baseAt N table s log y (Env.obj y))
      (Exit.neg g) x (fst z)) :=
    (mapTwo ByTable.testAt (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) proj)) (.refl _)).eqTrans val
  exact Parametric.make (.conjIntro (give (.conjIntro row (.impIntro (PRA.under _ (encodeData m link)))))
    (.conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide)) (inactive (by decide)))))

def combine (z : Term n) (left : Proof Δ (tree k N table p v s log bound y f x a))
    (right : Proof Δ (tree k N table p v s log bound y g w b)) :
    let F := joinCode 9 f g
    let X := evidencePair x w
    Proof Δ (tree k N table p v s log bound y F X (TreeScan.node (Cert.header F X y z) a b)) := by
  have L := Parametric.relabel (.refl _) (ProofTree.leftField 9 f g).symmEq (ProofTree.leftField 2 x w).symmEq left
  have R := Parametric.relabel (.refl _) (ProofTree.rightField 9 f g).symmEq (ProofTree.rightField 2 x w).symmEq right
  exact Parametric.make (.conjIntro (positive (by decide))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro (rebuild 2 x w) (.conjIntro L R))))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))

def packObject (z b : Term n) (self : Proof Δ (agrees s t t))
    (body : Proof Δ (tree k N table p v s log bound (Env.extended false y t) f x a)) :
    let F := tagTerm 10 f
    let X := tagTerm 3 (pair t x)
    Proof Δ (tree k N table p v s log bound y F X (TreeScan.node (Cert.header F X y z) a b)) := by
  have e := (ProofTree.leftField (Δ := Δ) 3 t x).symmEq
  have H := Parametric.relabel (mapTwo (extendFrame false) (.refl y) e) (tailEq (.numeral 10) f).symmEq
    (ProofTree.rightField 3 t x).symmEq body
  exact Parametric.make (.conjIntro (positive (by decide)) (.conjIntro (inactive (by decide))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro (rebuild 3 t x)
      (.conjIntro (Occurrence.transport e e self) H)))) (inactive (by decide)))))

def packNumber (z b : Term n)
    (body : Proof Δ (tree k N table p v s log bound (Env.extended true y t) f x a)) :
    let F := tagTerm 11 f
    let X := tagTerm 4 (pair t x)
    Proof Δ (tree k N table p v s log bound y F X (TreeScan.node (Cert.header F X y z) a b)) := by
  have e := (ProofTree.leftField (Δ := Δ) 4 t x).symmEq
  have H := Parametric.relabel (mapTwo (extendFrame true) (.refl y) e) (tailEq (.numeral 11) f).symmEq
    (ProofTree.rightField 4 t x).symmEq body
  exact Parametric.make (.conjIntro (positive (by decide)) (.conjIntro (inactive (by decide))
    (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ (.conjIntro (rebuild 4 t x) H))))))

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
