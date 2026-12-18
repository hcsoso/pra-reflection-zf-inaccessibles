import TimeTravelZF.BoundarySupplyHigherPhysical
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

namespace Saved
open Track.Batch (Directed)
open Prefix.Check (project)
variable {Y Z : Term n}

namespace Dependencies
variable {book row : Term n}
open Travel (size)

variable {T : Term n}
open Track.Batch (packet)

namespace Scope
variable {ledger : Term n}
open Exit (neg)

namespace Coverage
variable {slots : Term n}
open Annotation (consEq)

namespace Directory
variable {dir orig ident : Term n}
open Links.History (item)

namespace Stage

namespace Mobile
variable {pool bound : Term n}

namespace RoofStep

variable {α υ : Nat} {child : Aux.Tree} {bs : List Bool} {env : Term n}
open Command (witnessSite higherBody)

open Positive.FirstCut (continueAt)
variable {cursorCode objectsCode : Program 3}

open Prefix.Check (paged)
open Ledger.Seal

open Regularity
open Ledger.Facts (pt)
variable {α₀ υ₀ : Nat}

open Paste.Route
open ObjectWalk (pairElim)

namespace Higher
open Aux.Boundary (higher localRoofs withHigher)

namespace Control
variable {init : Program 1} {step rest : Program 3}

open Travel.Birth (boundedEdge)

variable {G : Term n}

def checkedAt (N p s log L w f x c : Term n) :=
  Formula.conj (Paste.admitted N p s log L w f x c) (Ledger.Physical.ok s c)

def opened (eq : Proof Δ (.eq f (tagTerm 10 F)))
    (old : Proof Δ (checkedAt N p s log L w f x c)) :
    Proof Δ (checkedAt N p s log L (Env.extended false w (TreeScan.lhs x))
      F (TreeScan.rhs x) (TreeScan.lhs c)) := by
  have info := Proof.conjLeft old
  have use := Proof.conjLeft info
  have tree := ProofTree.relabel (.refl _) eq (.refl _) (Proof.conjLeft use)
  have data := Proof.conjRight info
  have child := Proof.conjRight (.conjRight (ProofTree.object tree))
  have usable := Context.changeEnv (Reframe.extendEnv false _ (.conjRight use)) (Context.useExact child)
  exact .conjIntro (.conjIntro usable
    (.conjIntro (Ledger.TreeCheck.unpackObject tree (.conjLeft data))
      (.conjIntro (Inspect.unpackObject tree (.conjLeft (.conjRight data)))
        (Geometry.unpackObject tree (.conjRight (.conjRight data))))))
    (Ledger.Physical.unpackObject tree (.conjRight old))

def splitPair (eq : Proof Δ (.eq f (joinCode 9 F G)))
    (old : Proof Δ (checkedAt N p s log L w f x c)) :
    Proof Δ (.conj (checkedAt N p s log L w F (TreeScan.lhs x) (TreeScan.lhs c))
      (checkedAt N p s log L w G (TreeScan.rhs x) (TreeScan.rhs c))) := by
  have info := Proof.conjLeft old
  have use := Proof.conjLeft info
  have tree := ProofTree.relabel (.refl _) eq (.refl _) (Proof.conjLeft use)
  have data := Proof.conjRight info
  have both := Proof.conjRight (ProofTree.split tree)
  have left := ProofTree.relabel (.refl _) (pairFields.left _ _) (.refl _) (Proof.conjLeft both)
  have right := ProofTree.relabel (.refl _) (pairFields.right _ _) (.refl _) (Proof.conjRight both)
  have a := Ledger.TreeCheck.split tree (Proof.conjLeft data)
  have b := Inspect.split tree (Proof.conjLeft (Proof.conjRight data))
  have d := Geometry.split tree (Proof.conjRight (Proof.conjRight data))
  have e := Ledger.Physical.split tree (Proof.conjRight old)
  exact .conjIntro
    (.conjIntro (.conjIntro (Context.changeEnv (.conjRight use) (Context.useExact left))
      (.conjIntro (.conjLeft a) (.conjIntro (.conjLeft b) (.conjLeft d)))) (.conjLeft e))
    (.conjIntro (.conjIntro (Context.changeEnv (.conjRight use) (Context.useExact right))
      (.conjIntro (.conjRight a) (.conjIntro (.conjRight b) (.conjRight d)))) (.conjRight e))

def aligned (N p s log L w ctx xs cs : Term n) :=
  Formula.conj (Context.checks N p s log w ctx xs cs)
    (.conj (Ledger.TreeCheck.aligned L s ctx xs cs)
    (.conj (Inspect.aligned s ctx xs cs)
    (.conj (Geometry.aligned L s ctx xs cs) (Ledger.Physical.aligned s ctx xs cs))))

def prepend (head : Proof Δ (checkedAt N p s log L w f x c))
    (tail : Proof Δ (aligned N p s log L w ctx xs cs)) :
    Proof Δ (aligned N p s log L w (TreeScan.push f ctx) (TreeScan.push x xs) (TreeScan.push c cs)) := by
  have h₀ := Proof.conjLeft head
  have h₁ := Proof.conjRight h₀
  have h₂ := Proof.conjRight h₁
  have t₁ := Proof.conjRight tail
  have t₂ := Proof.conjRight t₁
  have t₃ := Proof.conjRight t₂
  exact .conjIntro (Paste.extend (.conjLeft tail) h₀)
    (.conjIntro (Ledger.TreeCheck.add (.conjLeft t₁) (.conjLeft h₁))
    (.conjIntro (Inspect.add (.conjLeft t₂) (.conjLeft h₂))
    (.conjIntro (Geometry.add (.conjLeft t₃) (.conjRight h₂))
      (Ledger.Physical.add (.conjRight t₃) (.conjRight head)))))

end Control
end Higher
end RoofStep
end Mobile
end Stage
end Directory
end Coverage
end Scope
end Dependencies
end Saved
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
