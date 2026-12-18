import TimeTravelZF.BoundaryTableCompose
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

namespace Direct
open ByTable (checks)

open OrdinaryCall.Copy (packetNote payload continued)
open ObjectWalk.DiagonalRead (accepts)

def firstResult (k : Nat) (driver : Program 3)
    (g i table log f t r w u l A B c C D T v L I J E P Q y ctx xs cs : Term n) :=
  let next := Term.unary .succ i
  let row := here k driver g next
  let q := ChoiceBatch.pasteData (header g).budget (markDot T) (Annotation.origin T) L I J E P Q
  let tag := packet (packetNote k v q t A B c C D) r (translated k v (Env.obj w))
  let X := payload k v t
  Formula.conj (continued k driver g i table log f t r w (Env.obj w) u l A B c C D v q)
    (.conj (Rows.done (snapshot k row.log row.board) (Env.obj w) (translated k v (Env.obj w)) (Env.obj w))
      (rows k driver g next table log y (TreeScan.push (neg f) ctx)
        (TreeScan.push X xs) (TreeScan.push (ByTable.leaf f X y tag) cs)))

def firstReturn (old : Proof Δ (armed k driver g i table log f x t r w (Env.obj w) u l A B c C D))
    (done : Proof Δ (delivered k driver g i table (neg f) T w (Env.obj w) v L I J E P Q))
    (width : Proof Δ (accepts (size (Env.obj w)) f))
    (envEq : Proof Δ (Context.equalEnv y w))
    (tail : Proof Δ (rows k driver g (.unary .succ i) table log y ctx xs cs)) :
    Proof Δ (firstResult k driver g i table log f t r w u l A B c C D T v L I J E P Q y ctx xs cs) := by
  have kept := OrdinaryCall.Copy.nest old done (Denials.direct f)
  have data := ByTable.ordinary (Proof.conjLeft (Proof.conjLeft kept))
  have rel := ByTable.reverseRows (Proof.conjRight done)
  exact .conjIntro kept (.conjIntro rel
    (ByTable.extend tail (ByTable.leafProof (ByTable.receive data width rel envEq))))

def firstLaw (k : Nat) (driver : Program 3)
    (g i table log f x t r w u l A B c C D T v L I J E P Q y ctx xs cs : Term n) :=
  Formula.imp (armed k driver g i table log f x t r w (Env.obj w) u l A B c C D)
    (.imp (delivered k driver g i table (neg f) T w (Env.obj w) v L I J E P Q)
    (.imp (accepts (size (Env.obj w)) f)
    (.imp (Context.equalEnv y w)
    (.imp (rows k driver g (.unary .succ i) table log y ctx xs cs)
      (firstResult k driver g i table log f t r w u l A B c C D T v L I J E P Q y ctx xs cs)))))

def firstLawProof (k : Nat) (driver : Program 3)
    (g i table log f x t r w u l A B c C D T v L I J E P Q y ctx xs cs : Term n) :
    Proof Δ (firstLaw k driver g i table log f x t r w u l A B c C D T v L I J E P Q y ctx xs cs) := by
  repeat apply Proof.impIntro
  exact firstReturn (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def firstInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (firstLaw k driver
      (.var 27) (.var 26) (.var 25) (.var 24) (.var 23) (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14)
      (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact firstLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Direct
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
