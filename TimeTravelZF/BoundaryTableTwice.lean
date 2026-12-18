import TimeTravelZF.BoundaryTableRank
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
open OrdinaryCall.Copy (packetNote payload)
variable {t₁ u₁ l₁ A₁ B₁ c₁ C₁ D₁ : Term n}

def relayPool (f x t r w m u l A B c C D : Term n) :=
  Travel.snoc .zero (datum .zero f x t r w m u l A B c C D)

def relayLive (old : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D))
    (time : Proof Δ (.eq B (.unary .succ A))) :
    Proof Δ (Mobile.live k driver g i table log (required f) (relayPool f x t r w m u l A B c C D)) :=
  Inputs.Archive.Entries.append (Mobile.empty _ _ _ _ _ _ _)
    (Mobile.encode (.conjIntro (withinSelf _) (.conjIntro time old)))

def twiceResult (k : Nat) (driver : Program 3)
    (g i table log a b f t r w u l A B c C D t₁ u₁ l₁ A₁ B₁ c₁ C₁ D₁ T v L I J E P Q y X ctx xs cs : Term n) :=
  let q := ChoiceBatch.pasteData (header g).budget (markDot t₁) (Annotation.origin t₁) l₁ A₁ B₁ c₁ C₁ D₁
  let note := packetNote k u₁ q t A B c C D
  let m := translated k u₁ (Env.obj w)
  let pool := relayPool f (payload k u₁ t) note r w m u l A B (remaining c q) (translated k u₁ C) (translated k u₁ D)
  Formula.conj (delivered k driver g (.unary .succ i) table (joinCode 9 (joinCode 2 a b) (neg f))
    T w (Env.obj w) v L I J E P Q)
    (selectedResult k driver g (.unary .succ i) table log a b f note r w m u l A B
      (remaining c q) (translated k u₁ C) (translated k u₁ D) T v L I J E P Q y X ctx xs cs pool (size .zero))

def twice (X : Term n)
    (old : Proof Δ (armed k driver g i table log f x t r w (Env.obj w) u l A B c C D))
    (time : Proof Δ (.eq B (.unary .succ A)))
    (first : Proof Δ (delivered k driver g i table (neg f) t₁ w (Env.obj w) u₁ l₁ A₁ B₁ c₁ C₁ D₁))
    (outer : Proof Δ (armed k driver g (.unary .succ i) table log (joinCode 9 (joinCode 2 a b) (neg f)) Y T R w (Env.obj w) v L I J E P Q))
    (cmd : Proof Δ (.eq (inputAt k driver g (.unary .succ i)) (.unary returnCode (packet T R (Env.obj w)))))
    (width : Proof Δ (ObjectWalk.DiagonalRead.accepts (size (Env.obj w)) f))
    (envEq : Proof Δ (Context.equalEnv y w))
    (left : Proof Δ (Inputs.inRange (Env.obj w) a))
    (right : Proof Δ (Inputs.inRange (Env.obj w) b))
    (edge : Proof Δ (boundedEdge (snapshot k (here k driver g i).log (here k driver g i).board) (pt w a) (pt w b)))
    (tail : Proof Δ (rows k driver g (two i) table log y ctx xs cs)) :
    Proof Δ (twiceResult k driver g i table log a b f t r w u l A B c C D t₁ u₁ l₁ A₁ B₁ c₁ C₁ D₁ T v L I J E P Q y X ctx xs cs) := by
  have kept := Proof.conjLeft (OrdinaryCall.Copy.nest old first (Denials.direct f))
  have done := nextDelivery first outer cmd
  exact .conjIntro done (selectPair X outer (relayLive kept time) (Travel.Birth.last _ _) done
    (ByTable.reverseRows (.conjRight first)) width envEq left right (carrySourceEdge first left right edge) tail)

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
