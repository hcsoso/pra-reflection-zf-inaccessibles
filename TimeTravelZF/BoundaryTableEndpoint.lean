import TimeTravelZF.BoundaryTableTenProof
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

def drawAgreement (step : Proof Δ (drawn k driver g i y j a e))
    (same : Proof Δ (agrees (snapshot k (here k driver g i).log (here k driver g i).board) x z)) :
    let dst := here k driver g (.unary .succ i)
    Proof Δ (agrees (snapshot k dst.log dst.board) x z) := by
  let src := here k driver g i
  have eq := Proof.conjRight (Proof.conjRight (Proof.conjRight step))
  have paid := (Preserve.debitDirected k src.log src.board).symmetric.edge same
  exact OrdinaryCall.changeAgreement (Paste.viewEq k (.conjLeft eq) (.conjRight eq))
    ((Preserve.directed k (header g).budget src.log (debit src.board) .zero j a e).symmetric.edge paid)

/-- The coordinate on the old page is exact. The point at that coordinate
on the live side only has to agree with the current argument. -/
def readCoordinate (id₀ : Proof Δ (identityAt k driver g i))
    (call : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D))
    (range₀ : Proof Δ (Inputs.inRange m a))
    (eq : Proof Δ (agrees (snapshot k (here k driver g i).log (here k driver g i).board)
      (Env.get m a) z)) :
    Endpoint Δ k u (here k driver g i).board (dot l .one A c C)
      (dot l .one A (header g).budget (indices (Annotation.origin t))) (pt w a) z := by
  let src := here k driver g i
  have old := Proof.conjLeft call
  have reg := Proof.conjLeft (Proof.conjRight call)
  have link := ChoiceBatch.unpack reg
  have val := Proof.conjRight (Proof.conjLeft old)
  have live := (Denials.unpack (Proof.conjLeft (Proof.conjRight val))).live
  have hist := Proof.conjLeft (Proof.conjRight (OrdinaryCall.identify old reg))
  have rows := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight old)))
  have hit := (mapTwo Lists.lookup hist.symmEq (.refl (pt w a))).eqTrans
    (Paste.Route.selected rows range₀)
  have len := (mapOne Lists.size hist.symmEq).eqTrans live.shape.length
  have early := replaceBound len (.refl _) (Grid.inside hit)
  have pivot := Paste.boundOf link.pivot
  have saved := extendBound (extendBound pivot
    (fitOfGap ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _))))) early
  have graph := mapOne .leftCode (Prefix.Check.graphEq (Δ := Δ) (archive k src.log) k src.board)
  have same := changeMem graph.symmEq (.conjLeft (.conjRight (.conjRight eq)))
  have right := Identity.read (Proof.conjLeft (Proof.conjLeft id₀)) same
  exact ⟨Env.get m a,⟨saved,.conjLeft right,
    Reserve.entry l A (header g).budget (Travel.Agreement.rangeSlot early),
    Reserve.entry l A c hit⟩, .conjLeft (.conjRight right),same⟩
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
