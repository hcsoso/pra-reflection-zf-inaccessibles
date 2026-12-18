import TimeTravelZF.BoundarySupplyRoofEdges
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

def readsAt (b C receiver I Y W : Term n) :=
  Formula.conj (Internal.lower (Physical.original receiver) (.unary .succ I))
    (.conj (Travel.slot C I Y) (Return.same b Y W))

def asEndpoint (id₀ : Proof Δ (Identity.state k p b))
    (reg : Proof Δ (registered k N p b receiver u l A B c C D))
    (seen : Proof Δ (readsAt b C receiver I Y W)) :
    Endpoint Δ k u b (dot l .one A c C)
      (dot l .one A N (indices (Physical.original receiver))) I W := by
  have link := ChoiceBatch.unpack reg
  have early := Proof.conjLeft seen
  have pivot := Paste.boundOf link.pivot
  have saved := extendBound (extendBound pivot
    (fitOfGap ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _))))) early
  have eq := Proof.conjRight (.conjRight seen)
  have right := Identity.read (Proof.conjLeft (Proof.conjLeft id₀)) eq
  exact ⟨Y,⟨saved,.conjLeft right,
    Reserve.entry l A N (Travel.Agreement.rangeSlot early),
    Reserve.entry l A c (.conjLeft (.conjRight seen))⟩,
    .conjLeft (.conjRight right),eq⟩

def alignedAt (k α υ : Nat) (driver : Program 3)
    (g i receiver C Y V z j : Term n) :=
  let mid := here k driver g (.unary .succ i)
  let w := Paste.resumed receiver
  Formula.conj (readsAt mid.board C receiver (pt w (.numeral α)) Y z)
    (readsAt mid.board C receiver (pt w (.numeral υ)) V j)

def inFrame (k α υ : Nat) (driver : Program 3) (g i receiver u : Term n) :=
  let dst := here k driver g (two i)
  let y := Merge.image k u (width k (here k driver g i).board)
  let w := Env.extended false (Paste.resumed receiver) y
  between k dst.board (pt w (.numeral (α+1))) (pt w .zero) (pt w (.numeral (υ+1)))

def restoreEdges (out : Proof Δ (effect k driver g i z j))
    (id₀ : Proof Δ (identityAt k driver g (.unary .succ i)))
    (link : Proof Δ (registration k driver g (.unary .succ i) (Physical.note receiver) u l A B c C D))
    (trip : Proof Δ (flown k driver g i receiver u l A B c C D))
    (match₀ : Proof Δ (alignedAt k α υ driver g i receiver C Y V z j)) :
    Proof Δ (inFrame k α υ driver g i receiver u) := by
  let b := (here k driver g i).board
  let mid := here k driver g (.unary .succ i)
  have result := Proof.conjLeft (.conjRight trip)
  have land := Proof.conjRight (.conjRight (.conjRight (.conjRight (.conjRight result))))
  have len := Proof.conjLeft (.conjRight (.conjRight out))
  have bound : Proof Δ (inBoard k mid.board (width k b)) :=
    replaceBound len.symmEq (.refl _) (withinSelf _)
  have eq := Proof.conjRight (.conjRight (.conjRight (.conjRight (.conjLeft out))))
  have hit := (mapTwo (Machine.ordinary k) eq (Frame.debitWidth k b).symmEq).eqTrans
    (born _ _ _ _ _ _ _ _)
  exact atChild α υ (Paste.resumed receiver) (transferBoth (Regularity.landed land)
    (asEndpoint id₀ link (.conjLeft match₀)) (asEndpoint id₀ link (.conjRight match₀))
    bound hit (.conjLeft (.conjRight (.conjRight (.conjRight out)))))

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
