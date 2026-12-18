import TimeTravelZF.BoundaryTablePair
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
open Travel.Birth (boundedEdge)

def joinedResult (k : Nat) (driver : Program 3)
    (g i table log a b f t r w m u l A B c C D T v L I J E P Q y X ctx xs cs : Term n) :=
  let q := ChoiceBatch.pasteData (header g).budget (markDot T) (Annotation.origin T) L I J E P Q
  let dst := here k driver g (.unary .succ i)
  let tag := returnTag k g T v L I J E P Q t r m A B c C D
  let Y := OrdinaryCall.Copy.payload k v t
  let tree := pairTree a b f y X Y tag
  let trees := TreeScan.push tree cs
  Formula.conj (OrdinaryCall.Copy.continued k driver g i table log f t r w m u l A B c C D v q)
    (.conj (rows k driver g (.unary .succ i) table log y
      (TreeScan.push (joinCode 9 (joinCode 2 a b) (neg f)) ctx) (TreeScan.push (evidencePair X Y) xs) trees)
    (.conj (Ledger.Physical.ok (snapshot k dst.log dst.board) tree) (.eq (Control.recordAt trees) tag)))

def joinReturn (X : Term n)
    (old : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D))
    (done : Proof Δ (delivered k driver g i table (joinCode 9 (joinCode 2 a b) (neg f)) T w M v L I J E P Q))
    (rel : Proof Δ (Rows.done (snapshot k (here k driver g i).log (here k driver g i).board)
      (Env.obj w) m M))
    (width : Proof Δ (ObjectWalk.DiagonalRead.accepts (size (Env.obj w)) f))
    (envEq : Proof Δ (Context.equalEnv y w))
    (edge : Proof Δ (boundedEdge (snapshot k (here k driver g (.unary .succ i)).log
      (here k driver g (.unary .succ i)).board) (pt y a) (pt y b)))
    (tail : Proof Δ (rows k driver g (.unary .succ i) table log y ctx xs cs)) :
    Proof Δ (joinedResult k driver g i table log a b f t r w m u l A B c C D T v L I J E P Q y X ctx xs cs) := by
  have result := secondLeaf old done rel width envEq
  exact .conjIntro (.conjLeft result) (.conjIntro
    (ByTable.extend tail (pairValid a b X (.conjRight result)))
    (.conjIntro (pairPhysical _ _ _ _ edge) (pairRecord _ _ _ _ _ _ _ _)))

def joinLaw (k : Nat) (driver : Program 3)
    (g i table log a b f x t r w m u l A B c C D T M v L I J E P Q y X ctx xs cs : Term n) :=
  let src := here k driver g i
  let dst := here k driver g (.unary .succ i)
  Formula.imp (armed k driver g i table log f x t r w m u l A B c C D)
    (.imp (delivered k driver g i table (joinCode 9 (joinCode 2 a b) (neg f)) T w M v L I J E P Q)
    (.imp (Rows.done (snapshot k src.log src.board) (Env.obj w) m M)
    (.imp (ObjectWalk.DiagonalRead.accepts (size (Env.obj w)) f)
    (.imp (Context.equalEnv y w)
    (.imp (boundedEdge (snapshot k dst.log dst.board) (pt y a) (pt y b))
    (.imp (rows k driver g (.unary .succ i) table log y ctx xs cs)
      (joinedResult k driver g i table log a b f t r w m u l A B c C D T v L I J E P Q y X ctx xs cs)))))))

def joinLawProof (k : Nat) (driver : Program 3)
    (g i table log a b f x t r w m u l A B c C D T M v L I J E P Q y X ctx xs cs : Term n) :
    Proof Δ (joinLaw k driver g i table log a b f x t r w m u l A B c C D T M v L I J E P Q y X ctx xs cs) := by
  repeat apply Proof.impIntro
  exact joinReturn X (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def joinInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (joinLaw k driver
      (.var 32) (.var 31) (.var 30) (.var 29) (.var 28) (.var 27) (.var 26) (.var 25) (.var 24) (.var 23) (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16)
      (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact joinLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
