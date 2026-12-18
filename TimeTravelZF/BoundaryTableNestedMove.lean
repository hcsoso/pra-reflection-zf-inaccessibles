import TimeTravelZF.BoundaryTableNestedLaw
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

def links (k : Nat) (N p v P V : Term n) :=
  ∀ {Γ : List (Formula n)} {x z u j l A B c C D : Term n},
    Link Γ k N p v x z u j l A B c C D → Link Γ k N P V x z u j l A B c C D

def changeData (shift : links k N p v P V) (old : Proof Δ (data k N p v bound z)) :
    Proof Δ (data k N P V bound z) := by
  have tail := Proof.conjRight old
  have rest := Proof.conjRight tail
  exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft tail)
    (.conjIntro (shift (ChoiceBatch.unpack (.conjLeft rest))).give (.conjRight rest)))

def move (shift : links k N p v P V) (live : Inputs.Archive.Link N s dst)
    (D : Directed s dst) (E : Directed (rise s) (rise dst)) :
    Parametric.Transport.Change (test k) (test k) N (world table p v) s (pair log bound)
      (world table P V) dst (pair log bound) := by
  refine ⟨fun h => D.symmetric.edge h,?_⟩
  intro Γ Y F X Z row
  have info := take row
  have use := ByTable.take (Proof.conjLeft info)
  exact give (.conjIntro (ByTable.give (.impIntro (ByTable.keepCaller live D E
    (.impElim (PRA.under _ use) assumeEq))))
    (.impIntro (changeData shift (.impElim (PRA.under _ (.conjRight info)) assumeEq))))

theorem riseWorld (table p v : Term n) :
    rise (world table p v) = world (rise table) (rise p) (rise v) := by
  simp only [world,pair,rise,Term.rename_binary]

theorem risePair (x y : Term n) : rise (pair x y) = pair (rise x) (rise y) := by
  simp only [pair,rise,Term.rename_binary]

def preserve (shift : links k (rise N) (rise p) (rise v) (rise P) (rise V))
    (live : Inputs.Archive.Link (rise N) (rise s) (rise dst))
    (D : Directed (rise s) (rise dst)) (E : Directed (rise (rise s)) (rise (rise dst)))
    (old : Proof Δ (tree k N table p v s log bound y f x c)) :
    Proof Δ (tree k N table P V dst log bound y f x c) := by
  refine Parametric.Transport.preserve ?_ old
  unfold Parametric.Transport.Raised
  rw [riseWorld,riseWorld,risePair]
  exact move shift live D E

def appendLog (a : Term n) (old : Proof Δ (tree k N table p v s log bound y f x c)) :
    Proof Δ (tree k N table p v s (Travel.snoc log a) bound y f x c) := by
  refine Parametric.Transport.preserve ?_ old
  unfold Parametric.Transport.Raised
  have eq : rise (Travel.snoc log a) = Travel.snoc (rise log) (rise a) := by
    simp only [Travel.snoc,TreeScan.push,rise,Term.rename_binary,Term.rename_zero]
  rw [riseWorld,risePair,risePair,eq]
  refine ⟨fun h => h,?_⟩
  intro Γ Y F X Z row
  have info := take row
  have use := ByTable.take (Proof.conjLeft info)
  exact give (.conjIntro (ByTable.give (.impIntro (ByTable.appendCaller _
    (.impElim (PRA.under _ use) assumeEq)))) (.conjRight info))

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
